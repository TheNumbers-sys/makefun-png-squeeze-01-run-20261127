// PNG Squeeze — lossless screenshot recompressor, Node.js stdlib only.
//
// Reads /input/<id>/image.png (1280x720 RGBA stored PNGs), writes the same
// pixels back as the smallest PNG it can: smallest colour form per image
// (palette / grey / RGB / RGBA / tRNS key), per-row filter choice, and the
// smallest DEFLATE stream among several zlib settings. Deterministic: fixed
// amounts of work, no clock, no randomness, no environment variation.
import { constants, deflateSync, inflateSync } from 'node:zlib';
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- CRC32
const CRC_TABLE: Uint32Array = (() => {
  const t = new Uint32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c >>> 0;
  }
  return t;
})();

function crc32(buf: Uint8Array): number {
  let c = 0xffffffff;
  for (let i = 0; i < buf.length; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}

function u32be(v: number): Uint8Array {
  const b = new Uint8Array(4);
  b[0] = (v >>> 24) & 0xff; b[1] = (v >>> 16) & 0xff; b[2] = (v >>> 8) & 0xff; b[3] = v & 0xff;
  return b;
}

function chunk(type: string, data: Uint8Array): Uint8Array {
  const tb = new Uint8Array([type.charCodeAt(0), type.charCodeAt(1), type.charCodeAt(2), type.charCodeAt(3)]);
  const out = new Uint8Array(12 + data.length);
  out.set(u32be(data.length), 0);
  out.set(tb, 4);
  out.set(data, 8);
  const crcIn = new Uint8Array(4 + data.length);
  crcIn.set(tb, 0); crcIn.set(data, 4);
  out.set(u32be(crc32(crcIn)), 8 + data.length);
  return out;
}

function ihdr(width: number, height: number, colourType: number): Uint8Array {
  const d = new Uint8Array(13);
  d.set(u32be(width), 0); d.set(u32be(height), 4);
  d[8] = 8; d[9] = colourType; d[10] = 0; d[11] = 0; d[12] = 0;
  return d;
}

function concat(parts: Uint8Array[]): Uint8Array {
  let n = 0;
  for (const p of parts) n += p.length;
  const out = new Uint8Array(n);
  let o = 0;
  for (const p of parts) { out.set(p, o); o += p.length; }
  return out;
}

function pngOf(chunks: [string, Uint8Array][]): Uint8Array {
  const sig = new Uint8Array([137, 80, 78, 71, 13, 10, 26, 10]);
  return concat([sig, ...chunks.map(([t, d]) => chunk(t, d))]);
}

// ---------------------------------------------------------------- decode
function paeth(left: number, up: number, upLeft: number): number {
  const p = left + up - upLeft;
  const pa = Math.abs(p - left), pb = Math.abs(p - up), pc = Math.abs(p - upLeft);
  if (pa <= pb && pa <= pc) return left;
  if (pb <= pc) return up;
  return upLeft;
}

interface Decoded { rgba: Uint8Array; width: number; height: number }

function decodePng(bytes: Uint8Array): Decoded {
  if (bytes.length < 8 || bytes[0] !== 137 || bytes[1] !== 80 || bytes[2] !== 78 || bytes[3] !== 71) {
    throw new Error('not a PNG');
  }
  let pos = 8;
  let width = 0, height = 0, bitDepth = 0, colourType = 0, interlace = 0;
  let plte: Uint8Array | null = null;
  let trns: Uint8Array | null = null;
  const idat: Uint8Array[] = [];
  while (pos + 8 <= bytes.length) {
    const len = (bytes[pos] << 24) | (bytes[pos + 1] << 16) | (bytes[pos + 2] << 8) | bytes[pos + 3];
    const type = String.fromCharCode(bytes[pos + 4], bytes[pos + 5], bytes[pos + 6], bytes[pos + 7]);
    const data = bytes.subarray(pos + 8, pos + 8 + len);
    if (type === 'IHDR') {
      width = (data[0] << 24) | (data[1] << 16) | (data[2] << 8) | data[3];
      height = (data[4] << 24) | (data[5] << 16) | (data[6] << 8) | data[7];
      bitDepth = data[8]; colourType = data[9]; interlace = data[12];
    } else if (type === 'PLTE') { plte = data; }
    else if (type === 'tRNS') { trns = data; }
    else if (type === 'IDAT') { idat.push(data); }
    else if (type === 'IEND') { break; }
    pos += 12 + len;
  }
  if (bitDepth !== 8 || interlace !== 0) throw new Error('unsupported PNG (bit depth / interlace)');
  const channels = colourType === 0 ? 1 : colourType === 2 ? 3 : colourType === 3 ? 1 : colourType === 4 ? 2 : 4;
  const bpp = channels; // bytes per pixel for filtering (bit depth 8)
  const stride = width * bpp;
  const raw = inflateSync(Buffer.concat(idat.map((d) => Buffer.from(d))));
  const samples = new Uint8Array(height * stride);
  let prev: Uint8Array | null = null;
  for (let y = 0; y < height; y++) {
    const at = y * (stride + 1);
    const f = raw[at];
    const row = raw.subarray(at + 1, at + 1 + stride);
    const out = samples.subarray(y * stride, (y + 1) * stride);
    for (let x = 0; x < stride; x++) {
      const a = x >= bpp ? out[x - bpp] : 0;
      const b = prev !== null ? prev[x] : 0;
      const c = prev !== null && x >= bpp ? prev[x - bpp] : 0;
      const v = row[x];
      let pred = 0;
      if (f === 0) pred = 0;
      else if (f === 1) pred = a;
      else if (f === 2) pred = b;
      else if (f === 3) pred = (a + b) >> 1;
      else if (f === 4) pred = paeth(a, b, c);
      else throw new Error('bad filter ' + f);
      out[x] = (v + pred) & 0xff;
    }
    prev = out;
  }
  // Convert samples to RGBA.
  const rgba = new Uint8Array(width * height * 4);
  if (colourType === 6) { rgba.set(samples); return { rgba, width, height }; }
  for (let i = 0, s = 0, d = 0; i < width * height; i++, d += 4) {
    if (colourType === 0) {
      const g = samples[s++];
      rgba[d] = g; rgba[d + 1] = g; rgba[d + 2] = g; rgba[d + 3] = 255;
    } else if (colourType === 2) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2]; rgba[d + 3] = 255; s += 3;
    } else if (colourType === 4) {
      const g = samples[s]; rgba[d] = g; rgba[d + 1] = g; rgba[d + 2] = g; rgba[d + 3] = samples[s + 1]; s += 2;
    } else if (colourType === 3) {
      const idx = samples[s++];
      rgba[d] = plte![idx * 3]; rgba[d + 1] = plte![idx * 3 + 1]; rgba[d + 2] = plte![idx * 3 + 2];
      rgba[d + 3] = trns !== null && idx < trns.length ? trns[idx] : 255;
    }
  }
  return { rgba, width, height };
}

// ---------------------------------------------------------------- analyse
interface Colour { rgba: number[]; word: number; count: number; first: number }
interface Analysis { opaque: boolean; grey: boolean; colours: Colour[] | null }

function analyse(rgba: Uint8Array): Analysis {
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let opaque = true, grey = true;
  const counts = new Map<number, number>();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  let colours: Colour[] | null = null;
  if (!many) {
    colours = [...counts.keys()].map((c) => {
      const b = new Uint8Array(Uint32Array.of(c).buffer);
      return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c)!, first: 0 };
    });
    // First occurrence of each colour (second pass; only when palette-sized).
    const seen = new Map<number, number>();
    for (let i = 0; i < n; i++) {
      const c = u32[i];
      if (!seen.has(c)) seen.set(c, i);
    }
    for (const col of colours) col.first = seen.get(col.word)!;
  }
  return { opaque, grey, colours };
}

// Single fully-transparent value usable as a tRNS key, or null.
function transparentKey(rgba: Uint8Array, grey: boolean): number | null {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesOf(rgba: Uint8Array, ct: number): Uint8Array {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}

interface PaletteForm { plte: Uint8Array; trns: Uint8Array | null; indices: Uint8Array }

function paletteForm(rgba: Uint8Array, colours: Colour[], order: string): PaletteForm {
  const lum = (c: Colour): number => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  const entries = [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    if (order === 'first') return x.first - y.first;
    if (order === 'rgb') {
      const rx = (x.rgba[0] << 16) | (x.rgba[1] << 8) | x.rgba[2];
      const ry = (y.rgba[0] << 16) | (y.rgba[1] << 8) | y.rgba[2];
      return rx - ry || x.rgba[3] - y.rgba[3];
    }
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map<number, number>(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0]; plte[i * 3 + 1] = c.rgba[1]; plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i])!;
  return { plte, trns, indices };
}

// ---------------------------------------------------------------- filters
function filterRow(type: number, cur: Uint8Array, prev: Uint8Array | null, bpp: number, out: Uint8Array): void {
  const n = cur.length;
  for (let x = 0; x < n; x++) {
    const a = x >= bpp ? cur[x - bpp] : 0;
    const b = prev !== null ? prev[x] : 0;
    const c = prev !== null && x >= bpp ? prev[x - bpp] : 0;
    let pred = 0;
    if (type === 1) pred = a;
    else if (type === 2) pred = b;
    else if (type === 3) pred = (a + b) >> 1;
    else if (type === 4) pred = paeth(a, b, c);
    out[x] = (cur[x] - pred) & 0xff;
  }
}

function signedSum(row: Uint8Array): number {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

const PAIR_SEEN = new Uint32Array(65536);
let pairStamp = 0;

function pairsOf(row: Uint8Array): number {
  pairStamp++;
  const stamp = pairStamp;
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (PAIR_SEEN[pair] !== stamp) { PAIR_SEEN[pair] = stamp; n++; }
  }
  return n;
}

type Choice = number | 'minsum' | 'pairs' | 'brute';

function filtered(samples: Uint8Array, width: number, height: number, bpp: number, choice: Choice): Uint8Array {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial: Uint8Array[] = [];
  for (let t = 0; t < 5; t++) {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    trial.push(row);
  }
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - 32768), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost: number;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1));
      else {
        cost = deflateSync(trial[t], before.length === 0
          ? { level: 4, memLevel: 9 }
          : { level: 4, memLevel: 9, dictionary: before }).length;
      }
      if (cost < best) { best = cost; type = t; }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ---------------------------------------------------------------- forms
interface Form {
  colourType: number; bpp: number; samples: Uint8Array;
  plte: Uint8Array | null; trns: Uint8Array | null; filters: Choice[];
}

function formsOf(rgba: Uint8Array): Form[] {
  const { opaque, grey, colours } = analyse(rgba);
  const forms: Form[] = [];
  if (colours !== null) {
    for (const [order, filters] of [
      ['count', [0 as Choice, 'minsum' as Choice, 'brute' as Choice]],
      ['luminance', [0 as Choice, 'minsum' as Choice, 'brute' as Choice]],
      ['first', [0 as Choice, 'minsum' as Choice]],
      ['rgb', [0 as Choice, 'minsum' as Choice]],
    ] as [string, Choice[]][]) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct: number;
  let trns: Uint8Array | null = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = ct === 0 ? 1 : ct === 4 ? 2 : ct === 2 ? 3 : 4;
  forms.push({
    colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns,
    filters: [0, 1, 2, 4, 'minsum', 'pairs', 'brute'],
  });
  return forms;
}

const SCREEN = { level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY };

function chunkBytes(form: Form): number {
  return (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
}

function pngOfForm(width: number, height: number, form: Form, idat: Uint8Array): Uint8Array {
  const chunks: [string, Uint8Array][] = [['IHDR', ihdr(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ---------------------------------------------------------------- custom DEFLATE
// A from-scratch DEFLATE encoder: lazy-matching LZ77 (hash chains, fixed work
// budget) + dynamic or fixed Huffman per 128 KiB block. Used only when its
// stream is smaller than zlib level 9's, so it can never hurt the score.
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

const LEN_CODE = new Uint16Array(259);
const LEN_EXT_BITS = new Uint8Array(259);
const LEN_EXT_VAL = new Uint16Array(259);
const DIST_CODE = new Uint8Array(32769);
const DIST_EXT_BITS = new Uint8Array(32769);
const DIST_EXT_VAL = new Uint16Array(32769);
for (let len = 3; len <= 258; len++) {
  if (len === 258) { LEN_CODE[258] = 285; LEN_EXT_BITS[258] = 0; LEN_EXT_VAL[258] = 0; continue; }
  for (let c = 0; c < 28; c++) {
    const max = LEN_BASE[c] + (1 << LEN_EXTRA[c]) - 1;
    if (len <= max) {
      LEN_CODE[len] = 257 + c; LEN_EXT_BITS[len] = LEN_EXTRA[c]; LEN_EXT_VAL[len] = len - LEN_BASE[c];
      break;
    }
  }
}
for (let d = 1; d <= 32768; d++) {
  for (let c = 0; c < 30; c++) {
    const max = DIST_BASE[c] + (1 << DIST_EXTRA[c]) - 1;
    if (d <= max) {
      DIST_CODE[d] = c; DIST_EXT_BITS[d] = DIST_EXTRA[c]; DIST_EXT_VAL[d] = d - DIST_BASE[c];
      break;
    }
  }
}

function adler32(data: Uint8Array): number {
  let a = 1, b = 0;
  for (let i = 0; i < data.length; i++) {
    a = (a + data[i]) % 65521;
    b = (b + a) % 65521;
  }
  return ((b << 16) | a) >>> 0;
}

class BitWriter {
  bytes: number[] = [];
  acc = 0;
  n = 0;
  bits(value: number, count: number): void {
    this.acc |= (value & ((1 << count) - 1)) << this.n;
    this.n += count;
    while (this.n >= 8) { this.bytes.push(this.acc & 0xff); this.acc >>>= 8; this.n -= 8; }
  }
  code(code: number, len: number): void {
    let r = 0;
    for (let i = 0; i < len; i++) r = (r << 1) | ((code >> i) & 1);
    this.bits(r, len);
  }
  finish(): Uint8Array {
    if (this.n > 0) this.bytes.push(this.acc & 0xff);
    return Uint8Array.from(this.bytes);
  }
}

interface HNode { f: number; seq: number; sym: number; left: HNode | null; right: HNode | null }

// Huffman code lengths from frequencies, capped at maxBits; null when the
// uncapped tree needs longer codes (caller falls back to fixed Huffman).
function huffmanLengths(freq: Uint32Array, maxBits: number): Uint8Array | null {
  const n = freq.length;
  const lens = new Uint8Array(n);
  const syms: number[] = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) syms.push(i);
  if (syms.length === 0) return lens;
  if (syms.length === 1) { lens[syms[0]] = 1; return lens; }
  let seq = 0;
  const heap: HNode[] = [];
  const less = (a: HNode, b: HNode): boolean => a.f < b.f || (a.f === b.f && a.seq < b.seq);
  const push = (node: HNode): void => {
    heap.push(node);
    let i = heap.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (!less(heap[i], heap[p])) break;
      const t = heap[i]; heap[i] = heap[p]; heap[p] = t;
      i = p;
    }
  };
  for (const s of syms) push({ f: freq[s], seq: seq++, sym: s, left: null, right: null });
  const pop = (): HNode => {
    const top = heap[0];
    const last = heap.pop()!;
    if (heap.length > 0) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1, r = l + 1;
        let m = i;
        if (l < heap.length && less(heap[l], heap[m])) m = l;
        if (r < heap.length && less(heap[r], heap[m])) m = r;
        if (m === i) break;
        const t = heap[i]; heap[i] = heap[m]; heap[m] = t;
        i = m;
      }
    }
    return top;
  };
  while (heap.length > 1) {
    const a = pop(), b = pop();
    push({ f: a.f + b.f, seq: seq++, sym: -1, left: a, right: b });
  }
  const root = heap[0];
  const stack: [HNode, number][] = [[root, 0]];
  let maxLen = 0;
  while (stack.length > 0) {
    const [node, depth] = stack.pop()!;
    if (node.sym >= 0) {
      lens[node.sym] = depth;
      if (depth > maxLen) maxLen = depth;
    } else {
      stack.push([node.left!, depth + 1]);
      stack.push([node.right!, depth + 1]);
    }
  }
  return maxLen > maxBits ? null : lens;
}

function canonicalCodes(lens: Uint8Array): Uint32Array {
  let max = 0;
  for (const l of lens) if (l > max) max = l;
  const blCount = new Uint32Array(max + 1);
  for (const l of lens) if (l > 0) blCount[l]++;
  const next = new Uint32Array(max + 2);
  let code = 0;
  for (let b = 1; b <= max; b++) { code = (code + blCount[b - 1]) << 1; next[b] = code; }
  const codes = new Uint32Array(lens.length);
  for (let i = 0; i < lens.length; i++) if (lens[i] > 0) codes[i] = next[lens[i]]++;
  return codes;
}

function fixedLitLen(sym: number): number {
  if (sym <= 143) return 8;
  if (sym <= 255) return 9;
  if (sym <= 279) return 7;
  return 8;
}

function fixedLitCode(sym: number): number {
  if (sym <= 143) return 0x30 + sym;
  if (sym <= 255) return 0x190 + (sym - 144);
  if (sym <= 279) return sym - 256;
  return 0xc0 + (sym - 280);
}

const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

interface BlockTokens {
  sym: Uint16Array; lenExtra: Uint16Array; distSym: Uint8Array; distExtra: Uint16Array;
  count: number; litFreq: Uint32Array; distFreq: Uint32Array;
}

const HASH_BITS = 15;
const HASH_SIZE = 1 << HASH_BITS;
const MAX_CHAIN = 1024;
const NICE_LEN = 128;

function hash3(buf: Uint8Array, p: number): number {
  return ((((buf[p] << 16) ^ (buf[p + 1] << 8) ^ buf[p + 2]) * 2654435761) >>> 17) & (HASH_SIZE - 1);
}

// Tokenize buf[start..end) with LZ77; positions before start are match sources.
function tokenize(buf: Uint8Array, start: number, end: number): BlockTokens {
  const cap = end - start + 1;
  const sym = new Uint16Array(cap);
  const lenExtra = new Uint16Array(cap);
  const distSym = new Uint8Array(cap);
  const distExtra = new Uint16Array(cap);
  const litFreq = new Uint32Array(288);
  const distFreq = new Uint32Array(30);
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(buf.length).fill(-1);
  let inserted = 0;
  const insertUpTo = (upto: number): void => {
    const lim = Math.min(upto, buf.length - 2);
    while (inserted < lim) {
      const h = hash3(buf, inserted);
      prev[inserted] = head[h];
      head[h] = inserted;
      inserted++;
    }
  };
  const bestMatch = (pos: number): { len: number; dist: number } | null => {
    if (pos + 3 > end) return null;
    const h = hash3(buf, pos);
    let cand = head[h];
    let bestLen = 2, bestDist = 0, chain = 0;
    const maxLen = Math.min(258, end - pos);
    const limit = pos - 32768;
    while (cand !== -1 && cand > limit && chain < MAX_CHAIN) {
      if (bestLen >= 3 && buf[cand + bestLen] !== buf[pos + bestLen]) {
        cand = prev[cand]; chain++;
        continue;
      }
      let len = 0;
      while (len < maxLen && buf[cand + len] === buf[pos + len]) len++;
      if (len > bestLen) {
        bestLen = len; bestDist = pos - cand;
        if (len >= NICE_LEN) break;
      }
      cand = prev[cand]; chain++;
    }
    return bestLen >= 3 ? { len: bestLen, dist: bestDist } : null;
  };
  let count = 0;
  let pos = start;
  while (pos < end) {
    insertUpTo(pos);
    const m1 = bestMatch(pos);
    if (m1 !== null) {
      let useIt = true;
      if (m1.len < 32 && pos + 1 < end) {
        insertUpTo(pos + 1);
        const m2 = bestMatch(pos + 1);
        if (m2 !== null && m2.len > m1.len) useIt = false;
      }
      if (useIt) {
        const code = LEN_CODE[m1.len];
        sym[count] = code; lenExtra[count] = LEN_EXT_VAL[m1.len];
        distSym[count] = DIST_CODE[m1.dist]; distExtra[count] = DIST_EXT_VAL[m1.dist];
        litFreq[code]++; distFreq[DIST_CODE[m1.dist]]++;
        count++;
        pos += m1.len;
        continue;
      }
    }
    const b = buf[pos];
    sym[count] = b; lenExtra[count] = 0; distSym[count] = 255; distExtra[count] = 0;
    litFreq[b]++;
    count++;
    pos++;
  }
  litFreq[256]++;
  return { sym, lenExtra, distSym, distExtra, count, litFreq, distFreq };
}

function emitBlock(w: BitWriter, t: BlockTokens, isLast: boolean): void {
  // Cost with fixed Huffman.
  let fixedBits = 3 + 7;
  for (let i = 0; i < t.count; i++) {
    fixedBits += fixedLitLen(t.sym[i]);
    if (t.distSym[i] !== 255) fixedBits += 5 + DIST_EXTRA[t.distSym[i]];
  }
  // Cost with dynamic Huffman.
  const litLens = huffmanLengths(t.litFreq, 15);
  const distLens = huffmanLengths(t.distFreq, 15);
  let dynBits = Infinity;
  let dyn: {
    litLens: Uint8Array; distLens: Uint8Array; litCodes: Uint32Array; distCodes: Uint32Array;
    hlit: number; hdist: number; hclen: number; clLens: Uint8Array; clCodes: Uint32Array;
    clSym: number[]; clExtra: number[]; clExtraBits: number[];
  } | null = null;
  if (litLens !== null && distLens !== null) {
    let hlit = 257;
    for (let i = 287; i >= 257; i--) if (litLens[i] > 0) { hlit = i + 1; break; }
    let hdist = 1;
    for (let i = 29; i >= 1; i--) if (distLens[i] > 0) { hdist = i + 1; break; }
    // Code-length sequence for litLens[0..hlit) + distLens[0..hdist).
    const all = new Uint8Array(hlit + hdist);
    all.set(litLens.subarray(0, hlit), 0);
    all.set(distLens.subarray(0, hdist), hlit);
    const clSym: number[] = [];
    const clExtra: number[] = [];
    const clExtraBits: number[] = [];
    const clFreq = new Uint32Array(19);
    let i = 0;
    while (i < all.length) {
      const v = all[i];
      if (v === 0) {
        let run = 0;
        while (i + run < all.length && all[i + run] === 0) run++;
        let r = run;
        while (r >= 11) { const take = Math.min(r, 138); clSym.push(18); clExtra.push(take - 11); clExtraBits.push(7); clFreq[18]++; r -= take; }
        if (r >= 3) { clSym.push(17); clExtra.push(r - 3); clExtraBits.push(3); clFreq[17]++; r = 0; }
        while (r > 0) { clSym.push(0); clExtra.push(0); clExtraBits.push(0); clFreq[0]++; r--; }
        i += run;
      } else {
        clSym.push(v); clExtra.push(0); clExtraBits.push(0); clFreq[v]++;
        let rep = 0;
        while (i + 1 + rep < all.length && all[i + 1 + rep] === v) rep++;
        let r = rep;
        while (r >= 3) { const take = Math.min(r, 6); clSym.push(16); clExtra.push(take - 3); clExtraBits.push(2); clFreq[16]++; r -= take; }
        while (r > 0) { clSym.push(v); clExtra.push(0); clExtraBits.push(0); clFreq[v]++; r--; }
        i += 1 + rep;
      }
    }
    const clLens = huffmanLengths(clFreq, 7);
    if (clLens !== null) {
      let hclen = 4;
      for (let k = 18; k >= 4; k--) if (clLens[CL_ORDER[k]] > 0) { hclen = k + 1; break; }
      let bits = 3 + 5 + 5 + 4 + 3 * hclen;
      for (let k = 0; k < clSym.length; k++) bits += clLens[clSym[k]] + clExtraBits[k];
      const litCodes = canonicalCodes(litLens);
      const distCodes = canonicalCodes(distLens);
      for (let k = 0; k < t.count; k++) {
        bits += litLens[t.sym[k]];
        if (t.distSym[k] !== 255) bits += LEN_EXTRA[t.sym[k] - 257] + distLens[t.distSym[k]] + DIST_EXTRA[t.distSym[k]];
      }
      bits += litLens[256];
      dynBits = bits;
      dyn = {
        litLens, distLens, litCodes, distCodes, hlit, hdist, hclen,
        clLens, clCodes: canonicalCodes(clLens), clSym, clExtra, clExtraBits,
      };
    }
  }
  if (dyn !== null && dynBits < fixedBits) {
    w.bits(isLast ? 1 : 0, 1);
    w.bits(2, 2);
    w.bits(dyn.hlit - 257, 5);
    w.bits(dyn.hdist - 1, 5);
    w.bits(dyn.hclen - 4, 4);
    for (let k = 0; k < dyn.hclen; k++) w.bits(dyn.clLens[CL_ORDER[k]], 3);
    for (let k = 0; k < dyn.clSym.length; k++) {
      w.code(dyn.clCodes[dyn.clSym[k]], dyn.clLens[dyn.clSym[k]]);
      if (dyn.clExtraBits[k] > 0) w.bits(dyn.clExtra[k], dyn.clExtraBits[k]);
    }
    for (let k = 0; k < t.count; k++) {
      w.code(dyn.litCodes[t.sym[k]], dyn.litLens[t.sym[k]]);
      if (t.distSym[k] !== 255) {
        w.bits(t.lenExtra[k], LEN_EXTRA[t.sym[k] - 257]);
        w.code(dyn.distCodes[t.distSym[k]], dyn.distLens[t.distSym[k]]);
        w.bits(t.distExtra[k], DIST_EXTRA[t.distSym[k]]);
      }
    }
    w.code(dyn.litCodes[256], dyn.litLens[256]);
  } else {
    w.bits(isLast ? 1 : 0, 1);
    w.bits(1, 2);
    for (let k = 0; k < t.count; k++) {
      w.code(fixedLitCode(t.sym[k]), fixedLitLen(t.sym[k]));
      if (t.distSym[k] !== 255) {
        w.bits(t.lenExtra[k], LEN_EXTRA[t.sym[k] - 257]);
        w.bits(t.distSym[k], 5);
        w.bits(t.distExtra[k], DIST_EXTRA[t.distSym[k]]);
      }
    }
    w.code(fixedLitCode(256), 7);
  }
}

const CUSTOM_BLOCK = 131072;

// Custom DEFLATE stream (zlib wrapper) for data, or null on any internal error.
function customDeflate(data: Uint8Array): Uint8Array | null {
  try {
    const w = new BitWriter();
    let base = 0;
    while (base < data.length) {
      const end = Math.min(data.length, base + CUSTOM_BLOCK);
      const prefixStart = Math.max(0, base - 32768);
      const buf = data.subarray(prefixStart, end);
      const tokens = tokenize(buf, base - prefixStart, buf.length);
      emitBlock(w, tokens, end === data.length);
      base = end;
    }
    const body = w.finish();
    const out = new Uint8Array(body.length + 6);
    out[0] = 0x78; out[1] = 0x9c;
    out.set(body, 2);
    out.set(u32be(adler32(data)), 2 + body.length);
    return out;
  } catch {
    return null;
  }
}

// ---------------------------------------------------------------- encode
function encode(rgba: Uint8Array, width: number, height: number): Uint8Array {
  let best: { form: Form; data: Uint8Array; bytes: number } | null = null;
  for (const form of formsOf(rgba)) {
    const chunks = chunkBytes(form);
    for (const choice of form.filters) {
      const data = filtered(form.samples, width, height, form.bpp, choice);
      const zlib = deflateSync(data, SCREEN);
      const bytes = zlib.length + chunks;
      if (best === null || bytes < best.bytes) best = { form, data, bytes };
    }
  }
  // Final DEFLATE: level 9, memLevel 9, two strategies, plus the custom
  // lazy-matching encoder — keep the smallest stream of the three.
  const { form, data } = best!;
  let idat: Uint8Array | null = null;
  for (const strategy of [constants.Z_DEFAULT_STRATEGY, constants.Z_FILTERED]) {
    const z = deflateSync(data, { level: 9, memLevel: 9, strategy });
    if (idat === null || z.length < idat.length) idat = new Uint8Array(z.buffer, z.byteOffset, z.length);
  }
  const custom = customDeflate(data);
  if (custom !== null && custom.length < idat!.length) idat = custom;
  return pngOfForm(width, height, form, idat!);
}

// ---------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(I).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), encode(image.rgba, image.width, image.height));
}
