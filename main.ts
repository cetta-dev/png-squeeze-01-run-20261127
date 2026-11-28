// png-squeeze-01 entry v2: lossless PNG recompression, Node builtins only.
//
// What v2 adds over v1 (fixed Paeth + min-sum rows, zlib 9):
//  1. More exact representations: palette under four orders (frequency,
//     value, first occurrence, luminance), grey + tRNS (colour type 0 with a
//     single transparent grey), grey+alpha (4), RGB (2), RGB + tRNS, RGBA (6).
//  2. More filterings per representation, all built in one pass over the
//     rows: every row unfiltered, every row Paeth, per-row minimum signed
//     sum, and per-row fewest distinct neighbouring byte pairs (the
//     heuristic the contest's own scale compressor screens with).
//     Candidates are screened with zlib level 6; the two finalists are
//     re-weighed at level 9 (the leader also with Z_FILTERED). For a
//     non-palette champion, a brute-force stream (each row's filter chosen
//     by deflating its five trials against the stream built so far) is
//     weighed as one more candidate.
//  3. The winning filtered stream is then also compressed with an own
//     optimal-parse deflater (hash-chain match finding, exact length-limited
//     Huffman costs from package-merge, shortest-path parse iterated twice,
//     fixed/dynamic Huffman blocks chosen by exact bit count). The smaller
//     of that and zlib's stream wins; the custom stream is verified by
//     inflating it back before use, with zlib as the fallback.
// Deterministic: no clocks, no randomness — every choice is a function of
// the input bytes, so two runs write identical files.

import { deflateSync, inflateSync, constants as ZC } from 'node:zlib';
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- PNG bits
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
const SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
function pngOf(chunks) {
  let size = SIG.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIG, 0);
  let at = SIG.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    for (let i = 0; i < 4; i++) out[at + 4 + i] = type.charCodeAt(i);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}
function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

// ---------------------------------------------------------------- decoding
// The inputs are stored PNGs (colour type 6, filter 0 rows), but the decoder
// below unfilters any row filter so it does not rely on that.
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}
function decodeRgba(bytes) {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8, width = 0, height = 0, colourType = -1;
  const idat = [];
  while (at < bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    if (type === 'IHDR') {
      width = view.getUint32(at + 8);
      height = view.getUint32(at + 12);
      colourType = bytes[at + 8 + 9];
    } else if (type === 'IDAT') idat.push(data);
    at += 12 + len;
  }
  if (colourType !== 6) throw new Error(`input colour type ${colourType}, expected 6`);
  const stride = width * 4;
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat));
  const rgba = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1, o = y * stride, p = o - stride;
    if (ft === 0) rgba.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) for (let i = 0; i < stride; i++) rgba[o + i] = raw[src + i] + (i >= 4 ? rgba[o + i - 4] : 0);
    else if (ft === 2) for (let i = 0; i < stride; i++) rgba[o + i] = raw[src + i] + (y > 0 ? rgba[p + i] : 0);
    else if (ft === 3) for (let i = 0; i < stride; i++) rgba[o + i] = raw[src + i] + (((i >= 4 ? rgba[o + i - 4] : 0) + (y > 0 ? rgba[p + i] : 0)) >> 1);
    else if (ft === 4) for (let i = 0; i < stride; i++) {
      const a = i >= 4 ? rgba[o + i - 4] : 0, b = y > 0 ? rgba[p + i] : 0, c = y > 0 && i >= 4 ? rgba[p + i - 4] : 0;
      rgba[o + i] = raw[src + i] + paeth(a, b, c);
    } else throw new Error(`row ${y} filter ${ft}`);
  }
  return { rgba, width, height };
}

// ---------------------------------------------------------------- filters
function filterRowInto(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) { out.set(cur); return; }
  if (type === 1) { for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0); return; }
  if (type === 2) { for (let i = 0; i < n; i++) out[i] = cur[i] - (prev ? prev[i] : 0); return; }
  if (type === 3) { for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev ? prev[i] : 0)) >> 1); return; }
  for (let i = 0; i < n; i++) {
    const a = i >= bpp ? cur[i - bpp] : 0, b = prev ? prev[i] : 0, c = prev && i >= bpp ? prev[i - bpp] : 0;
    out[i] = cur[i] - paeth(a, b, c);
  }
}
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) { const v = row[i]; s += v < 128 ? v : 256 - v; }
  return s;
}
const pairStamp = new Int32Array(65536);
let pairEpoch = 0;
function pairsCount(row) {
  pairEpoch++;
  let distinct = 0;
  for (let i = 1; i < row.length; i++) {
    const k = (row[i - 1] << 8) | row[i];
    if (pairStamp[k] !== pairEpoch) { pairStamp[k] = pairEpoch; distinct++; }
  }
  return distinct;
}
/**
 * Build the filtered raw stream for several modes in one pass: each mode is
 * a fixed filter number or 'minsum' / 'pairs' (per-row choice by that cost).
 * Returns a Map from mode to raw bytes.
 */
function filterImageModes(samples, width, height, bpp, modes) {
  const stride = width * bpp;
  const raws = new Map();
  for (const m of modes) raws.set(m, new Uint8Array(height * (stride + 1)));
  const trials = Array.from({ length: 5 }, () => new Uint8Array(stride));
  const wantFixed = modes.filter((m) => typeof m === 'number');
  const wantMinsum = modes.includes('minsum');
  const wantPairs = modes.includes('pairs');
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const base = y * (stride + 1);
    for (let t = 0; t < 5; t++) filterRowInto(t, cur, prev, bpp, trials[t]);
    for (const f of wantFixed) {
      const raw = raws.get(f);
      raw[base] = f;
      raw.set(trials[f], base + 1);
    }
    if (wantMinsum) {
      let best = Infinity, bt = 0;
      for (let t = 0; t < 5; t++) { const s = signedSum(trials[t]); if (s < best) { best = s; bt = t; } }
      const raw = raws.get('minsum');
      raw[base] = bt;
      raw.set(trials[bt], base + 1);
    }
    if (wantPairs) {
      let best = Infinity, bt = 0;
      for (let t = 0; t < 5; t++) { const s = pairsCount(trials[t]); if (s < best) { best = s; bt = t; } }
      const raw = raws.get('pairs');
      raw[base] = bt;
      raw.set(trials[bt], base + 1);
    }
  }
  return raws;
}
/**
 * Per-row filter choice by measured deflate cost: each row's five trials
 * (filter byte included) are deflated at level 4 against the last 32 KiB of
 * the stream chosen so far, and the cheapest trial is kept. Sequential —
 * row y's dictionary is rows < y as chosen. This is the 'brute' choice the
 * contest's reference compressor screens with.
 */
function filterImageBrute(samples, width, height, bpp) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trials = Array.from({ length: 5 }, () => new Uint8Array(stride + 1));
  for (let t = 0; t < 5; t++) trials[t][0] = t;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const base = y * (stride + 1);
    const before = raw.subarray(Math.max(0, base - 32768), base);
    let best = Infinity, bt = 0;
    for (let t = 0; t < 5; t++) {
      filterRowInto(t, cur, prev, bpp, trials[t].subarray(1));
      const cost = before.length === 0
        ? deflateSync(trials[t], { level: 4, memLevel: 9 }).length
        : deflateSync(trials[t], { level: 4, memLevel: 9, dictionary: before }).length;
      if (cost < best) { best = cost; bt = t; }
    }
    raw.set(trials[bt], base);
  }
  return raw;
}

// ------------------------------------------------- optimal-parse deflater
// A zlib stream writer: hash-chain match finding, then a shortest-path
// parse under Huffman code-length costs (exact length-limited lengths via
// package-merge), iterated; emission picks fixed vs dynamic Huffman per
// block by exact bit count, and the better of one block vs blocks split at
// fixed input offsets.
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const LEN_SYM = new Int32Array(259);
const DIST_SYM = new Int32Array(32769);
{
  for (let s = 0; s < 29; s++) {
    const hi = s === 28 ? 258 : LEN_BASE[s] + ((1 << LEN_EXTRA[s]) - 1);
    for (let l = LEN_BASE[s]; l <= hi; l++) LEN_SYM[l] = s;
  }
  for (let s = 0; s < 30; s++) {
    const hi = DIST_BASE[s] + ((1 << DIST_EXTRA[s]) - 1);
    for (let d = DIST_BASE[s]; d <= hi && d <= 32768; d++) DIST_SYM[d] = s;
  }
}
function mergeCounts(a, b) {
  const out = [];
  let i = 0, j = 0;
  while (i < a.length && j < b.length) {
    if (a[i][0] === b[j][0]) { out.push([a[i][0], a[i][1] + b[j][1]]); i++; j++; }
    else if (a[i][0] < b[j][0]) out.push(a[i++]);
    else out.push(b[j++]);
  }
  while (i < a.length) out.push(a[i++]);
  while (j < b.length) out.push(b[j++]);
  return out;
}
/** Exact length-limited Huffman code lengths (package-merge). */
function buildLengths(freqs, maxBits) {
  const n = freqs.length;
  const lengths = new Int32Array(n);
  const syms = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) syms.push(i);
  if (syms.length === 0) return lengths;
  if (syms.length === 1) { lengths[syms[0]] = 1; return lengths; }
  syms.sort((a, b) => freqs[a] - freqs[b] || a - b);
  const m = syms.length;
  const leaves = syms.map((s, j) => ({ w: freqs[s], counts: [[j, 1]] }));
  let list = leaves;
  for (let level = 1; level < maxBits; level++) {
    const packages = [];
    for (let k = 0; k + 1 < list.length; k += 2) {
      const a = list[k], b = list[k + 1];
      packages.push({ w: a.w + b.w, counts: mergeCounts(a.counts, b.counts) });
    }
    const merged = [];
    let i = 0, j = 0;
    while (i < leaves.length && j < packages.length) {
      if (leaves[i].w <= packages[j].w) merged.push(leaves[i++]);
      else merged.push(packages[j++]);
    }
    while (i < leaves.length) merged.push(leaves[i++]);
    while (j < packages.length) merged.push(packages[j++]);
    list = merged;
  }
  const take = 2 * m - 2;
  const cnt = new Float64Array(m);
  for (let k = 0; k < take; k++) for (const [j, c] of list[k].counts) cnt[j] += c;
  for (let j = 0; j < m; j++) lengths[syms[j]] = cnt[j];
  return lengths;
}
function canonicalCodes(lengths) {
  const count = new Int32Array(16);
  for (let i = 0; i < lengths.length; i++) if (lengths[i] > 0) count[lengths[i]]++;
  const next = new Int32Array(16);
  let code = 0;
  for (let b = 1; b <= 15; b++) { code = (code + count[b - 1]) << 1; next[b] = code; }
  const codes = new Int32Array(lengths.length);
  for (let i = 0; i < lengths.length; i++) if (lengths[i] > 0) codes[i] = next[lengths[i]]++;
  return codes;
}
function revBits(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) { r = (r << 1) | (code & 1); code >>>= 1; }
  return r;
}
class BitWriter {
  constructor(cap) { this.buf = new Uint8Array(Math.max(1024, cap)); this.len = 0; this.acc = 0; this.nbits = 0; }
  grow(need) {
    if (this.len + need <= this.buf.length) return;
    const nb = new Uint8Array(Math.max(this.buf.length * 2, this.len + need));
    nb.set(this.buf.subarray(0, this.len));
    this.buf = nb;
  }
  bits(value, count) {
    this.acc |= value << this.nbits;
    this.nbits += count;
    while (this.nbits >= 8) {
      this.grow(1);
      this.buf[this.len++] = this.acc & 0xff;
      this.acc >>>= 8;
      this.nbits -= 8;
    }
  }
  finish() {
    if (this.nbits > 0) { this.grow(1); this.buf[this.len++] = this.acc & 0xff; this.acc = 0; this.nbits = 0; }
    return this.buf.subarray(0, this.len);
  }
}
const HASH_BITS = 16, HASH_SIZE = 1 << HASH_BITS;
function hash3(data, i) {
  const v = (data[i] << 16) ^ (data[i + 1] << 8) ^ data[i + 2];
  return ((v * 2654435761) >>> (32 - HASH_BITS)) & (HASH_SIZE - 1);
}
function matchLength(data, a, b, maxLen, dv) {
  let len = 0;
  const base = data.byteOffset;
  while (len + 4 <= maxLen) {
    if (dv.getUint32(base + a + len) !== dv.getUint32(base + b + len)) break;
    len += 4;
  }
  while (len < maxLen && data[a + len] === data[b + len]) len++;
  return len;
}
/**
 * For every position: the longest match (len/dist), the nearest match, and
 * the longest match at a small distance (<= 256) — the DP weighs all three.
 */
function findMatches(data, maxChain) {
  const n = data.length;
  const matchLen = new Uint16Array(n);
  const matchDist = new Int32Array(n);
  const nearLen = new Uint16Array(n);
  const nearDist = new Int32Array(n);
  const locLen = new Uint16Array(n);
  const locDist = new Int32Array(n);
  const M = { matchLen, matchDist, nearLen, nearDist, locLen, locDist };
  if (n < 3) return M;
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const dv = new DataView(data.buffer, data.byteOffset, data.byteLength);
  for (let i = 0; i < n; i++) {
    if (i + 2 >= n) break;
    const h = hash3(data, i);
    let cand = head[h];
    const maxLen = Math.min(258, n - i);
    if (maxLen >= 3 && cand >= 0) {
      let best = 0, bestDist = 0, near = 0, nearD = 0, loc = 0, locD = 0;
      let limit = maxChain;
      let steps = 0;
      while (cand >= 0 && steps < limit) {
        const dist = i - cand;
        if (dist > 32768) break;
        steps++;
        let len = 0;
        if (best === 0 || data[cand + best] === data[i + best]) {
          len = matchLength(data, cand, i, maxLen, dv);
        }
        if (len >= 3) {
          if (near === 0) { near = len; nearD = dist; }
          if (dist <= 256 && len > loc) { loc = len; locD = dist; }
          if (len > best) {
            best = len; bestDist = dist;
            if (best >= maxLen) break;
            if (best >= 128) limit = Math.min(limit, steps + 2);
            else if (best >= 32) limit = Math.min(limit, steps + 6);
          }
        }
        cand = prev[cand];
      }
      if (best >= 3) { matchLen[i] = best; matchDist[i] = bestDist; }
      if (near >= 3) { nearLen[i] = near; nearDist[i] = nearD; }
      if (loc >= 3) { locLen[i] = loc; locDist[i] = locD; }
    }
    prev[i] = head[h];
    head[h] = i;
  }
  return M;
}
function countFreqs(kind, A, B, count) {
  const litFreq = new Float64Array(288);
  const distFreq = new Float64Array(30);
  for (let t = 0; t < count; t++) {
    if (kind[t] === 0) litFreq[A[t]]++;
    else { litFreq[257 + LEN_SYM[A[t]]]++; distFreq[DIST_SYM[B[t]]]++; }
  }
  litFreq[256]++;
  return { litFreq, distFreq };
}
function greedyTokens(data, M, kind, A, B, pos) {
  const n = data.length;
  let count = 0, i = 0;
  while (i < n) {
    const L = M.matchLen[i];
    if (L >= 3) { kind[count] = 1; A[count] = L; B[count] = M.matchDist[i]; pos[count] = i; count++; i += L; }
    else { kind[count] = 0; A[count] = data[i]; B[count] = 0; pos[count] = i; count++; i++; }
  }
  return count;
}
function dpTokens(data, M, litCost, lenCost, distCost, kind, A, B, pos) {
  const n = data.length;
  const cost = new Float64Array(n + 1);
  const choice = new Uint16Array(n);
  const choiceDist = new Int32Array(n);
  const mLen = M.matchLen, mDist = M.matchDist, nLen = M.nearLen, nDist = M.nearDist, lLen = M.locLen, lDist = M.locDist;
  for (let i = n - 1; i >= 0; i--) {
    let bestCost = litCost[data[i]] + cost[i + 1];
    let bestLen = 0, bestDist = 0;
    for (let rep = 0; rep < 3; rep++) {
      let L, D;
      if (rep === 0) { L = mLen[i]; D = mDist[i]; }
      else if (rep === 1) { L = lLen[i]; D = lDist[i]; if (L < 3 || D === mDist[i]) continue; }
      else { L = nLen[i]; D = nDist[i]; if (L < 3 || D === mDist[i] || D === lDist[i]) continue; }
      if (L < 3) continue;
      const dc = distCost[D];
      const lim = Math.min(L, n - i);
      const top = Math.min(lim, 12);
      for (let l = 3; l <= top; l++) {
        const c = lenCost[l] + dc + cost[i + l];
        if (c < bestCost) { bestCost = c; bestLen = l; bestDist = D; }
      }
      for (let s = 5; s < 29; s++) {
        const b = LEN_BASE[s];
        if (b > 12 && b < lim) {
          const c = lenCost[b] + dc + cost[i + b];
          if (c < bestCost) { bestCost = c; bestLen = b; bestDist = D; }
        }
      }
      if (lim > 12) {
        const c = lenCost[lim] + dc + cost[i + lim];
        if (c < bestCost) { bestCost = c; bestLen = lim; bestDist = D; }
      }
    }
    cost[i] = bestCost;
    choice[i] = bestLen;
    if (bestLen > 0) choiceDist[i] = bestDist;
  }
  let count = 0, i = 0;
  while (i < n) {
    const L = choice[i];
    if (L > 0) { kind[count] = 1; A[count] = L; B[count] = choiceDist[i]; pos[count] = i; count++; i += L; }
    else { kind[count] = 0; A[count] = data[i]; B[count] = 0; pos[count] = i; count++; i++; }
  }
  return count;
}
function costModel(litFreq, distFreq) {
  const litLens = buildLengths(litFreq, 15);
  const distLens = buildLengths(distFreq, 15);
  const litCost = new Float64Array(288);
  for (let i = 0; i < 288; i++) litCost[i] = litLens[i] > 0 ? litLens[i] : 15;
  const lenCost = new Float64Array(259);
  for (let l = 3; l <= 258; l++) { const s = LEN_SYM[l]; lenCost[l] = litCost[257 + s] + LEN_EXTRA[s]; }
  const distCost = new Float64Array(32769);
  const dc = new Float64Array(30);
  for (let s = 0; s < 30; s++) dc[s] = (distLens[s] > 0 ? distLens[s] : 15) + DIST_EXTRA[s];
  for (let d = 1; d <= 32768; d++) distCost[d] = dc[DIST_SYM[d]];
  return { litCost, lenCost, distCost };
}

const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
const FIXED_LIT = (() => { const a = new Int32Array(288); for (let i = 0; i < 288; i++) a[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8; return a; })();
const FIXED_DIST = (() => { const a = new Int32Array(30); a.fill(5); return a; })();
function rleLengthOps(lengths) {
  const ops = [];
  let i = 0;
  const n = lengths.length;
  while (i < n) {
    const v = lengths[i];
    if (v === 0) {
      let run = 0;
      while (i + run < n && lengths[i + run] === 0) run++;
      i += run;
      while (run >= 11) { const u = Math.min(run, 138); ops.push([18, u]); run -= u; }
      if (run >= 3) { ops.push([17, run]); run = 0; }
      while (run-- > 0) ops.push([0, 0]);
    } else {
      ops.push([v, 0]);
      i++;
      let run = 0;
      while (i + run < n && lengths[i + run] === v) run++;
      i += run;
      while (run >= 3) { const u = Math.min(run, 6); ops.push([16, u]); run -= u; }
      while (run-- > 0) ops.push([v, 0]);
    }
  }
  return ops;
}
function blockPlan(kind, A, B, from, to) {
  const litFreq = new Float64Array(288);
  const distFreq = new Float64Array(30);
  for (let t = from; t < to; t++) {
    if (kind[t] === 0) litFreq[A[t]]++;
    else { litFreq[257 + LEN_SYM[A[t]]]++; distFreq[DIST_SYM[B[t]]]++; }
  }
  litFreq[256]++;
  const tokenBits = (litLens, distLens) => {
    let bits = 0;
    for (let t = from; t < to; t++) {
      if (kind[t] === 0) bits += litLens[A[t]];
      else {
        const ls = LEN_SYM[A[t]], ds = DIST_SYM[B[t]];
        bits += litLens[257 + ls] + LEN_EXTRA[ls] + distLens[ds] + DIST_EXTRA[ds];
      }
    }
    return bits + litLens[256];
  };
  const fixedBits = 3 + tokenBits(FIXED_LIT, FIXED_DIST);
  const litLens = buildLengths(litFreq, 15);
  let distLens = buildLengths(distFreq, 15);
  if (!distFreq.some((f) => f > 0)) { distLens = new Int32Array(30); distLens[0] = 1; }
  let lastLit = 287;
  while (lastLit > 257 && litLens[lastLit] === 0) lastLit--;
  let lastDist = 29;
  while (lastDist > 0 && distLens[lastDist] === 0) lastDist--;
  const combined = [...litLens.slice(0, lastLit + 1), ...distLens.slice(0, lastDist + 1)];
  const ops = rleLengthOps(combined);
  const clFreq = new Float64Array(19);
  for (const [s] of ops) clFreq[s]++;
  let clLens = buildLengths(clFreq, 7);
  if (clFreq.filter((f) => f > 0).length === 1) {
    const used = clFreq.findIndex((f) => f > 0);
    clLens = new Int32Array(19);
    clLens[used] = 1;
    clLens[used === 0 ? 1 : 0] = 1;
  }
  let hclen = 19;
  while (hclen > 4 && clLens[CL_ORDER[hclen - 1]] === 0) hclen--;
  let headerBits = 3 + 5 + 5 + 4 + hclen * 3;
  for (const [s] of ops) headerBits += clLens[s] + (s === 16 ? 2 : s === 17 ? 3 : s === 18 ? 7 : 0);
  const dynBits = headerBits + tokenBits(litLens, distLens);
  if (dynBits < fixedBits) {
    return { dynamic: true, bits: dynBits, litLens, distLens, lastLit, lastDist, ops, clLens, hclen };
  }
  return { dynamic: false, bits: fixedBits, litLens: FIXED_LIT, distLens: FIXED_DIST };
}
function emitBlock(bw, kind, A, B, from, to, plan, isFinal) {
  bw.bits(isFinal ? 1 : 0, 1);
  if (!plan.dynamic) {
    bw.bits(1, 2);
  } else {
    bw.bits(2, 2);
    bw.bits(plan.lastLit + 1 - 257, 5);
    bw.bits(plan.lastDist + 1 - 1, 5);
    bw.bits(plan.hclen - 4, 4);
    for (let i = 0; i < plan.hclen; i++) bw.bits(plan.clLens[CL_ORDER[i]], 3);
    const clCodes = canonicalCodes(plan.clLens);
    const clRev = new Int32Array(19);
    for (let i = 0; i < 19; i++) if (plan.clLens[i]) clRev[i] = revBits(clCodes[i], plan.clLens[i]);
    for (const [s, v] of plan.ops) {
      bw.bits(clRev[s], plan.clLens[s]);
      if (s === 16) bw.bits(v - 3, 2);
      else if (s === 17) bw.bits(v - 3, 3);
      else if (s === 18) bw.bits(v - 11, 7);
    }
  }
  const litCodes = canonicalCodes(plan.litLens);
  const distCodes = canonicalCodes(plan.distLens);
  const litRev = new Int32Array(288), distRev = new Int32Array(30);
  for (let i = 0; i < 288; i++) if (plan.litLens[i]) litRev[i] = revBits(litCodes[i], plan.litLens[i]);
  for (let i = 0; i < 30; i++) if (plan.distLens[i]) distRev[i] = revBits(distCodes[i], plan.distLens[i]);
  for (let t = from; t < to; t++) {
    if (kind[t] === 0) {
      bw.bits(litRev[A[t]], plan.litLens[A[t]]);
    } else {
      const ls = LEN_SYM[A[t]], ds = DIST_SYM[B[t]];
      bw.bits(litRev[257 + ls], plan.litLens[257 + ls]);
      if (LEN_EXTRA[ls]) bw.bits(A[t] - LEN_BASE[ls], LEN_EXTRA[ls]);
      bw.bits(distRev[ds], plan.distLens[ds]);
      if (DIST_EXTRA[ds]) bw.bits(B[t] - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
  }
  bw.bits(litRev[256], plan.litLens[256]);
}
function adler32(data) {
  let a = 1, b = 0;
  const MOD = 65521, NMAX = 5552;
  for (let i = 0; i < data.length;) {
    const end = Math.min(i + NMAX, data.length);
    for (; i < end; i++) { a += data[i]; b += a; }
    a %= MOD; b %= MOD;
  }
  return ((b << 16) | a) >>> 0;
}
/** Optimal-parse deflate of `data` into a complete zlib stream. */
function deflateOpt(data, maxChain) {
  const n = data.length;
  const M = findMatches(data, maxChain);
  const kind = new Uint8Array(n + 1);
  const A = new Int32Array(n + 1);
  const B = new Int32Array(n + 1);
  const pos = new Int32Array(n + 1);
  let count = greedyTokens(data, M, kind, A, B, pos);
  for (let it = 0; it < 2; it++) {
    const { litFreq, distFreq } = countFreqs(kind, A, B, count);
    const model = costModel(litFreq, distFreq);
    count = dpTokens(data, M, model.litCost, model.lenCost, model.distCost, kind, A, B, pos);
  }
  const splitBytes = 524288;
  const partitions = [[[0, count]]];
  if (n > splitBytes) {
    const cuts = [];
    let nextCut = splitBytes;
    for (let t = 0; t < count; t++) {
      if (pos[t] >= nextCut) { cuts.push(t); nextCut += splitBytes; }
    }
    if (cuts.length > 0) {
      const part = [];
      let prev = 0;
      for (const c of cuts) { part.push([prev, c]); prev = c; }
      part.push([prev, count]);
      partitions.push(part);
    }
  }
  let bestPart = null, bestBits = Infinity;
  for (const part of partitions) {
    let bits = 0;
    const plans = part.map(([f, t]) => { const p = blockPlan(kind, A, B, f, t); bits += p.bits; return p; });
    if (bits < bestBits) { bestBits = bits; bestPart = { part, plans }; }
  }
  const bw = new BitWriter(Math.ceil(bestBits / 8) + 64);
  bestPart.part.forEach(([f, t], bi) => {
    emitBlock(bw, kind, A, B, f, t, bestPart.plans[bi], bi === bestPart.part.length - 1);
  });
  const body = bw.finish();
  const out = new Uint8Array(2 + body.length + 4);
  out[0] = 0x78; out[1] = 0xda;
  out.set(body, 2);
  const ad = adler32(data);
  out[2 + body.length] = (ad >>> 24) & 255;
  out[2 + body.length + 1] = (ad >>> 16) & 255;
  out[2 + body.length + 2] = (ad >>> 8) & 255;
  out[2 + body.length + 3] = ad & 255;
  return out;
}

// ---------------------------------------------------------------- encoding
/** Every exact representation of the image, with its non-IDAT byte cost. */
function representations(rgba, width, height) {
  const npix = width * height;
  const counts = new Map();
  let allGrey = true, allOpaque = true, partialAlpha = false;
  const transparentRgbs = new Set();
  const transparentGreys = new Set();
  for (let i = 0; i < npix; i++) {
    const o = i * 4;
    const r = rgba[o], g = rgba[o + 1], b = rgba[o + 2], a = rgba[o + 3];
    if (r !== g || g !== b) allGrey = false;
    if (a !== 255) {
      allOpaque = false;
      if (a !== 0) partialAlpha = true;
      else { transparentRgbs.add((r << 16) | (g << 8) | b); if (r === g && g === b) transparentGreys.add(r); }
    }
    const key = ((r * 256 + g) * 256 + b) * 256 + a;
    counts.set(key, (counts.get(key) ?? 0) + 1);
  }
  const reps = [];
  const BASE = 57; // signature + IHDR + IDAT framing + IEND
  const CHANNEL_MODES = [0, 4, 'minsum', 'pairs'];
  if (counts.size <= 256) {
    const byFreq = [...counts.entries()].sort((x, y) => y[1] - x[1]).map(([k]) => k);
    const byValue = [...counts.keys()].sort((x, y) => x - y);
    const byFirst = [];
    { const seen = new Set(); for (let i = 0; i < npix; i++) { const o = i * 4; const key = ((rgba[o] * 256 + rgba[o + 1]) * 256 + rgba[o + 2]) * 256 + rgba[o + 3]; if (!seen.has(key)) { seen.add(key); byFirst.push(key); } } }
    const lumOf = (k) => { const b = k % 256, g = ((k / 65536) | 0) % 256, r = (k / 16777216) | 0; return 299 * r + 587 * g + 114 * (((k / 256) | 0) % 256) + b * 0; };
    const byLum = [...counts.keys()].sort((x, y) => {
      const ax = x % 256, ay = y % 256;
      if ((ax === 255) !== (ay === 255)) return ax === 255 ? 1 : -1;
      const d = lumOf(x) - lumOf(y);
      return d !== 0 ? d : x - y;
    });
    const orders = [byFreq, byValue, byFirst, byLum];
    const seenOrders = new Set();
    for (const entries of orders) {
      const sig = entries.join(',');
      if (seenOrders.has(sig)) continue;
      seenOrders.add(sig);
      const indexOf = new Map(entries.map((k, i) => [k, i]));
      const plte = new Uint8Array(entries.length * 3);
      const alphas = new Uint8Array(entries.length);
      entries.forEach((k, i) => {
        const a = k % 256, b = ((k / 256) | 0) % 256, g = ((k / 65536) | 0) % 256, r = (k / 16777216) | 0;
        plte[i * 3] = r; plte[i * 3 + 1] = g; plte[i * 3 + 2] = b;
        alphas[i] = a;
      });
      let tlen = alphas.length;
      while (tlen > 0 && alphas[tlen - 1] === 255) tlen--;
      const samples = new Uint8Array(npix);
      for (let i = 0; i < npix; i++) {
        const o = i * 4;
        samples[i] = indexOf.get(((rgba[o] * 256 + rgba[o + 1]) * 256 + rgba[o + 2]) * 256 + rgba[o + 3]);
      }
      reps.push({
        colourType: 3, bpp: 1, samples, plte, trns: tlen > 0 ? alphas.slice(0, tlen) : null,
        overhead: BASE + plte.length + 12 + (tlen > 0 ? tlen + 12 : 0),
        modes: [0, 'minsum', 'pairs'],
      });
    }
  }
  if (allGrey && allOpaque) {
    const samples = new Uint8Array(npix);
    for (let i = 0; i < npix; i++) samples[i] = rgba[i * 4];
    reps.push({ colourType: 0, bpp: 1, samples, plte: null, trns: null, overhead: BASE, modes: CHANNEL_MODES });
  } else if (allGrey) {
    if (!partialAlpha && transparentGreys.size === 1) {
      const v = [...transparentGreys][0];
      const samples = new Uint8Array(npix);
      for (let i = 0; i < npix; i++) samples[i] = rgba[i * 4];
      reps.push({ colourType: 0, bpp: 1, samples, plte: null, trns: Uint8Array.of(0, v), overhead: BASE + 14, modes: CHANNEL_MODES });
    }
    const samples = new Uint8Array(npix * 2);
    for (let i = 0; i < npix; i++) { samples[i * 2] = rgba[i * 4]; samples[i * 2 + 1] = rgba[i * 4 + 3]; }
    reps.push({ colourType: 4, bpp: 2, samples, plte: null, trns: null, overhead: BASE, modes: CHANNEL_MODES });
  } else if (allOpaque) {
    const samples = new Uint8Array(npix * 3);
    for (let i = 0, j = 0; i < npix; i++, j += 3) {
      samples[j] = rgba[i * 4]; samples[j + 1] = rgba[i * 4 + 1]; samples[j + 2] = rgba[i * 4 + 2];
    }
    reps.push({ colourType: 2, bpp: 3, samples, plte: null, trns: null, overhead: BASE, modes: CHANNEL_MODES });
  } else if (!partialAlpha && transparentRgbs.size === 1) {
    const key = [...transparentRgbs][0];
    const trns = new Uint8Array(6);
    trns[1] = (key >> 16) & 255; trns[3] = (key >> 8) & 255; trns[5] = key & 255;
    const samples = new Uint8Array(npix * 3);
    for (let i = 0, j = 0; i < npix; i++, j += 3) {
      samples[j] = rgba[i * 4]; samples[j + 1] = rgba[i * 4 + 1]; samples[j + 2] = rgba[i * 4 + 2];
    }
    reps.push({ colourType: 2, bpp: 3, samples, plte: null, trns, overhead: BASE + 18, modes: CHANNEL_MODES });
  }
  if (reps.length === 0 || (!allOpaque && !allGrey && counts.size > 256 && (partialAlpha || transparentRgbs.size !== 1))) {
    reps.push({ colourType: 6, bpp: 4, samples: rgba, plte: null, trns: null, overhead: BASE, modes: CHANNEL_MODES });
  }
  return reps;
}

function encode(rgba, width, height) {
  const reps = representations(rgba, width, height);
  // Phase 1: screen every (representation, filter mode) with zlib level 6.
  const screened = [];
  for (const rep of reps) {
    const raws = filterImageModes(rep.samples, width, height, rep.bpp, rep.modes);
    for (const mode of rep.modes) {
      const raw = raws.get(mode);
      const z = deflateSync(raw, { level: 6 });
      screened.push({ rep, raw, screenBytes: rep.overhead + z.length });
    }
  }
  screened.sort((a, b) => a.screenBytes - b.screenBytes);
  // Phase 2: the two best-screened raws at zlib level 9 (default strategy),
  // plus a Z_FILTERED pass on whichever of them leads.
  const finalists = screened.slice(0, 2).map((cand) => {
    const idat = deflateSync(cand.raw, { level: 9 });
    return { rep: cand.rep, raw: cand.raw, idat: new Uint8Array(idat), total: cand.rep.overhead + idat.length };
  });
  finalists.sort((a, b) => a.total - b.total);
  {
    const lead = finalists[0];
    const idat = deflateSync(lead.raw, { level: 9, strategy: ZC.Z_FILTERED });
    if (lead.rep.overhead + idat.length < lead.total) {
      lead.idat = new Uint8Array(idat);
      lead.total = lead.rep.overhead + idat.length;
    }
  }
  let best = finalists[0];
  // Phase 2b: for a non-palette champion representation, also build the
  // brute-force filtered stream of the same samples and weigh it at level 9
  // both ways. (On palette data brute force measured worse, so it is
  // skipped there.)
  let bruteCand = null;
  if (best.rep.colourType !== 3) {
    const rawB = filterImageBrute(best.rep.samples, width, height, best.rep.bpp);
    const idat = deflateSync(rawB, { level: 9 });
    bruteCand = { rep: best.rep, raw: rawB, idat: new Uint8Array(idat), total: best.rep.overhead + idat.length };
    if (bruteCand.total < best.total) best = bruteCand;
  }
  // Phase 3: optimal-parse deflate of the leading raw(s), verified by
  // inflating back; the best zlib stream stays as the fallback. With a
  // brute candidate, deflate it when its level-9 total is within 3% of the
  // champion's (level-9 ranking mispredicts the optimal-parse ranking by
  // up to ~3%), and the champion when it is within 1% of brute's.
  const optTargets = [];
  if (bruteCand) {
    const champ = finalists[0];
    if (bruteCand.total <= champ.total * 1.03) optTargets.push(bruteCand);
    if (champ.total <= bruteCand.total * 1.01) optTargets.push(champ);
    if (optTargets.length === 0) optTargets.push(best);
  } else {
    optTargets.push(best);
    if (finalists.length > 1 && finalists[1].raw !== best.raw && finalists[1].total <= best.total * 1.003) {
      optTargets.push(finalists[1]);
    }
  }
  for (const target of optTargets) {
    try {
      const stream = deflateOpt(target.raw, target.raw.length > 4_500_000 ? 96 : 128);
      const back = inflateSync(stream);
      if (back.length !== target.raw.length) continue;
      let same = true;
      for (let i = 0; i < back.length; i++) if (back[i] !== target.raw[i]) { same = false; break; }
      if (!same) continue;
      const total = target.rep.overhead + stream.length;
      if (total < best.total) best = { rep: target.rep, raw: target.raw, idat: stream, total };
    } catch {
      // fall through with the zlib stream
    }
  }
  const { rep } = best;
  const head = [['IHDR', ihdrOf(width, height, rep.colourType)]];
  if (rep.plte) head.push(['PLTE', rep.plte]);
  if (rep.trns) head.push(['tRNS', rep.trns]);
  return pngOf([...head, ['IDAT', best.idat], ['IEND', new Uint8Array(0)]]);
}

// ---------------------------------------------------------------- driver
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const { rgba, width, height } = decodeRgba(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), encode(rgba, width, height));
}
