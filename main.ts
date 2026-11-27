// png-squeeze-01 v6 — lossless PNG compressor, Node 22 stdlib only.
//
// Architecture (original work, written from scratch for this entry):
//  * PNG decode (own decoder) -> RGBA pixels.
//  * Colour-form reduction: palette (several orderings), grey, grey+alpha,
//    RGB, RGB+tRNS, RGBA. Forms are ranked by a quick zlib-6 size of their
//    minimum-sum filtered stream.
//  * Filter choice per row: several global strategies (min-sum, min-entropy,
//    all-Paeth, all-Up, all-Sub) are ranked by a fast compressor-cost
//    estimator: a greedy LZ77 parse whose symbol frequencies are converted
//    to an entropy bit estimate. Only the best 1-2 strategies per form get a
//    full compression pass.
//  * DEFLATE in the zopfli style, one engine: hash-chain longest-match
//    finding, optimal-parsing shortest-path DP with exact Huffman bit costs
//    (iterated), greedy optimal block splitting with exact per-block
//    fixed-vs-dynamic choice, length-limited Huffman via package-merge.
//  * Fixed work budgets only (no wall clock, no environment, no randomness):
//    effort per image is allocated by its estimated output size, which is
//    what the score rewards (small-scale instances earn far more points
//    per saved byte).
//
// Contract: node /bot/main.ts reads /input/<id>/image.png (or
// $MAKEFUN_INPUT_DIR) for i001..i008 and writes /output/<id>/image.png
// (or $MAKEFUN_OUTPUT_DIR), creating directories as needed. Deterministic:
// two runs write identical bytes.

import { readFileSync, writeFileSync, mkdirSync } from 'node:fs';
import { inflateSync, deflateSync } from 'node:zlib';

const W = 1280;
const H = 720;
const IDS = ['i001', 'i002', 'i003', 'i004', 'i005', 'i006', 'i007', 'i008'];
const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR || '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR || '/output';

// ---------------------------------------------------------------------------
// DEFLATE tables (RFC 1951)
// ---------------------------------------------------------------------------

const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
// Lengths at which the (length symbol, extra-bit count) changes, plus 258.
const LEN_BOUNDARY = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
// Code-length-code symbol order for dynamic headers.
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

// length -> literal/length symbol (257..285)
const LEN_SYM = new Int16Array(259);
for (let s = 0; s < 29; s++) {
  for (let l = LEN_BASE[s]; l < (s + 1 < 29 ? LEN_BASE[s + 1] : 259); l++) LEN_SYM[l] = 257 + s;
}
// distance -> distance symbol (0..29)
const DIST_SYM = new Int16Array(32769);
for (let s = 0; s < 30; s++) {
  for (let d = DIST_BASE[s]; d < (s + 1 < 30 ? DIST_BASE[s + 1] : 32769); d++) DIST_SYM[d] = s;
}
// Fixed Huffman code lengths.
const FIXED_LL_LEN = new Int16Array(288);
for (let i = 0; i < 144; i++) FIXED_LL_LEN[i] = 8;
for (let i = 144; i < 256; i++) FIXED_LL_LEN[i] = 9;
for (let i = 256; i < 280; i++) FIXED_LL_LEN[i] = 7;
for (let i = 280; i < 288; i++) FIXED_LL_LEN[i] = 8;
const FIXED_D_LEN = new Int16Array(32).fill(5);
// Fixed bit cost of a match of a given length / distance (symbol bits + extra bits).
const FIXED_LEN_COST = new Float64Array(259);
for (let l = 3; l <= 258; l++) FIXED_LEN_COST[l] = FIXED_LL_LEN[LEN_SYM[l]] + LEN_EXTRA[LEN_SYM[l] - 257];
const FIXED_DIST_COST = new Float64Array(32769);
for (let d = 1; d <= 32768; d++) FIXED_DIST_COST[d] = 5 + DIST_EXTRA[DIST_SYM[d]];

// ---------------------------------------------------------------------------
// CRC-32 (PNG) and Adler-32 (zlib)
// ---------------------------------------------------------------------------

const CRC_TABLE = new Int32Array(256);
for (let n = 0; n < 256; n++) {
  let c = n;
  for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
  CRC_TABLE[n] = c;
}
function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
function adler32(bytes) {
  let a = 1;
  let b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) {
      a += bytes[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------------------------------------------------------------------------
// Bit writer (DEFLATE packs bits LSB-first; Huffman codes are written MSB-first,
// so codes are stored bit-reversed and emitted with writeBits)
// ---------------------------------------------------------------------------

class BitWriter {
  constructor() {
    this.bytes = [];
    this.bitbuf = 0;
    this.bitcnt = 0;
  }
  writeBits(value, count) {
    this.bitbuf |= (value & (count === 32 ? 0xffffffff : (1 << count) - 1)) << this.bitcnt;
    this.bitcnt += count;
    while (this.bitcnt >= 8) {
      this.bytes.push(this.bitbuf & 0xff);
      this.bitbuf >>>= 8;
      this.bitcnt -= 8;
    }
  }
  // Write a Huffman code given its (bit-reversed) code value and length.
  writeCode(revCode, len) {
    this.writeBits(revCode, len);
  }
  // Align to a byte boundary with zero bits, return the byte array.
  finish() {
    if (this.bitcnt > 0) {
      this.bytes.push(this.bitbuf & 0xff);
      this.bitbuf = 0;
      this.bitcnt = 0;
    }
    return Uint8Array.from(this.bytes);
  }
}

function reverseBits(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) {
    r = (r << 1) | (code & 1);
    code >>>= 1;
  }
  return r;
}

// ---------------------------------------------------------------------------
// Length-limited Huffman code lengths via the package-merge algorithm.
// freq: array-like of counts. Returns Int16Array of lengths (0 = unused).
// Guarantees every used symbol a length in [1, maxBits].
// ---------------------------------------------------------------------------

function lengthLimitedLengths(freq, maxBits) {
  const n = freq.length;
  const lens = new Int16Array(n);
  const used = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) used.push(i);
  const m = used.length;
  if (m === 0) return lens;
  if (m === 1) {
    lens[used[0]] = 1;
    return lens;
  }
  used.sort((a, b) => (freq[a] - freq[b]) || (a - b));
  // Items are {w, syms}. Level 0 is the singletons, kept for merging.
  const singletons = used.map((s) => ({ w: freq[s], syms: [s] }));
  let cur = singletons;
  const limit = 2 * m - 2;
  for (let level = 1; level < maxBits; level++) {
    const packaged = [];
    for (let i = 0; i + 1 < cur.length; i += 2) {
      packaged.push({ w: cur[i].w + cur[i + 1].w, syms: cur[i].syms.concat(cur[i + 1].syms) });
    }
    const merged = [];
    let a = 0;
    let b = 0;
    while (a < packaged.length && b < singletons.length) {
      if (packaged[a].w <= singletons[b].w) merged.push(packaged[a++]);
      else merged.push(singletons[b++]);
    }
    while (a < packaged.length) merged.push(packaged[a++]);
    while (b < singletons.length) merged.push(singletons[b++]);
    cur = merged.length > limit ? merged.slice(0, limit) : merged;
  }
  for (const it of cur) for (const s of it.syms) lens[s]++;
  // Safety: any used symbol that somehow got length 0 or over the limit is
  // repaired (should not happen, but a corrupt code would be fatal).
  for (const s of used) {
    if (lens[s] === 0) lens[s] = maxBits;
    else if (lens[s] > maxBits) lens[s] = maxBits;
  }
  return lens;
}

// Canonical Huffman codes from lengths. Returns {codes, revCodes, maxLen}.
function canonicalCodes(lens) {
  let maxLen = 0;
  for (let i = 0; i < lens.length; i++) if (lens[i] > maxLen) maxLen = lens[i];
  const blCount = new Int32Array(maxLen + 1);
  for (let i = 0; i < lens.length; i++) if (lens[i]) blCount[lens[i]]++;
  const nextCode = new Int32Array(maxLen + 1);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Int32Array(lens.length);
  const revCodes = new Int32Array(lens.length);
  for (let i = 0; i < lens.length; i++) {
    if (lens[i]) {
      codes[i] = nextCode[lens[i]]++;
      revCodes[i] = reverseBits(codes[i], lens[i]);
    }
  }
  return { codes, revCodes, maxLen };
}

// ---------------------------------------------------------------------------
// DEFLATE compressor (zopfli style, one engine)
// ---------------------------------------------------------------------------

// Scratch buffers reused across calls (grown as needed).
const scratch = { n: 0, head: null, prev: null, lengths: null, dists: null, lengths2: null, dists2: null, lengths3: null, dists3: null, costs: null, choice: null, choiceDist: null };
function getScratch(n) {
  if (scratch.n < n) {
    scratch.n = n;
    scratch.head = new Int32Array(32768);
    scratch.prev = new Int32Array(n);
    scratch.lengths = new Uint16Array(n);
    scratch.dists = new Uint16Array(n);
    scratch.lengths2 = new Uint16Array(n);
    scratch.dists2 = new Uint16Array(n);
    scratch.lengths3 = new Uint16Array(n);
    scratch.dists3 = new Uint16Array(n);
    scratch.costs = new Float64Array(n + 1);
    scratch.choice = new Int16Array(n + 1);
    scratch.choiceDist = new Uint16Array(n + 1);
  }
  return scratch;
}

function hash3(d, i) {
  return ((d[i] << 10) ^ (d[i + 1] << 5) ^ d[i + 2]) & 0x7fff;
}

// Longest-match finding over the whole stream. Writes, for every position,
// THREE candidates: the longest match overall (lengths/dists), the longest
// match at a near distance (<= 256, lengths2/dists2) and the longest match
// at a mid distance (<= 8192, lengths3/dists3 — this is where previous-row
// matches live for RGB/RGBA). A slightly shorter match at a small distance
// is often far cheaper (distance extra bits) than the longest match at a
// far distance; an optimal parser that only ever sees the longest match
// cannot choose it. chainLimit bounds the hash-chain walk.
function findMatches(data, chainLimit) {
  const n = data.length;
  const s = getScratch(n);
  const head = s.head;
  const prev = s.prev;
  const lengths = s.lengths;
  const dists = s.dists;
  const lengths2 = s.lengths2;
  const dists2 = s.dists2;
  const lengths3 = s.lengths3;
  const dists3 = s.dists3;
  head.fill(-1);
  for (let i = 0; i < n; i++) {
    let bestLen = 0;
    let bestDist = 0;
    let bestVerified = false;
    let nearLen = 0;
    let nearDist = 0;
    let nearVerified = false;
    let midLen = 0;
    let midDist = 0;
    let midVerified = false;
    if (i + 2 < n) {
      const maxLen = n - i > 258 ? 258 : n - i;
      // Continue the previous position's matches: each gives a lower bound
      // for the same distance at this position.
      if (i > 0 && lengths[i - 1] > 1) {
        const d = dists[i - 1];
        const p = i - d;
        if (p >= 0) {
          let l = lengths[i - 1] - 1;
          while (l < maxLen && data[p + l] === data[i + l]) l++;
          if (l > 0) {
            bestLen = l;
            bestDist = d;
            bestVerified = true;
          }
        }
      }
      if (i > 0 && lengths2[i - 1] > 1) {
        const d = dists2[i - 1];
        const p = i - d;
        if (p >= 0) {
          let l = lengths2[i - 1] - 1;
          while (l < maxLen && data[p + l] === data[i + l]) l++;
          if (l > 0) {
            nearLen = l;
            nearDist = d;
            nearVerified = true;
          }
        }
      }
      if (i > 0 && lengths3[i - 1] > 1) {
        const d = dists3[i - 1];
        const p = i - d;
        if (p >= 0) {
          let l = lengths3[i - 1] - 1;
          while (l < maxLen && data[p + l] === data[i + l]) l++;
          if (l > 0) {
            midLen = l;
            midDist = d;
            midVerified = true;
          }
        }
      }
      const h = hash3(data, i);
      let p = head[h];
      let steps = 0;
      while (p >= 0 && steps < chainLimit) {
        steps++;
        const d = i - p;
        if (d > 32768) break;
        // The candidate belongs to the smallest band its distance fits;
        // the band's best length is the bar it must beat.
        let bandLen;
        let bandDist;
        let bandVerified;
        if (d <= 256) {
          bandLen = nearLen;
          bandDist = nearDist;
          bandVerified = nearVerified;
        } else if (d <= 8192) {
          bandLen = midLen;
          bandDist = midDist;
          bandVerified = midVerified;
        } else {
          bandLen = bestLen;
          bandDist = bestDist;
          bandVerified = bestVerified;
        }
        if (bandLen < maxLen && data[p + bandLen] === data[i + bandLen]) {
          const start = d === bandDist && bandVerified ? bandLen : 0;
          let l = start;
          while (l < maxLen && data[p + l] === data[i + l]) l++;
          if (l > bandLen) {
            if (d <= 256) {
              nearLen = l;
              nearDist = d;
              nearVerified = true;
            } else if (d <= 8192) {
              midLen = l;
              midDist = d;
              midVerified = true;
            }
            if (l > bestLen) {
              bestLen = l;
              bestDist = d;
              bestVerified = true;
            }
            if (l >= maxLen) break;
          }
        }
        p = prev[p];
      }
      prev[i] = head[h];
      head[h] = i;
    }
    lengths[i] = bestLen;
    dists[i] = bestDist;
    lengths2[i] = nearLen;
    dists2[i] = nearDist;
    lengths3[i] = midLen;
    dists3[i] = midDist;
  }
  return s;
}

// Optimal parsing: shortest path over the stream with exact Huffman bit
// costs. llCost[288] and dCost[32] are per-symbol bit costs. Considers the
// three match candidates at each position (longest overall, longest near,
// longest mid). Returns the LZ77 sequence as parallel arrays: isLit
// (1 = literal), val (literal byte or match length), dist (match distance,
// 0 for literals).
function optimalParse(data, lengths, dists, lengths2, dists2, lengths3, dists3, llCost, dCost) {
  const n = data.length;
  const s = getScratch(n);
  const costs = s.costs;
  const choice = s.choice;
  const choiceDist = s.choiceDist;
  costs.fill(Infinity, 0, n + 1);
  costs[0] = 0;
  choice[0] = 0;
  // Per-length bit cost (length symbol + extra bits) and per-distance cost.
  const lenCost = new Float64Array(259);
  for (let l = 3; l <= 258; l++) lenCost[l] = llCost[LEN_SYM[l]] + LEN_EXTRA[LEN_SYM[l] - 257];
  const distCost = new Float64Array(32769);
  for (let d = 1; d <= 32768; d++) distCost[d] = dCost[DIST_SYM[d]] + DIST_EXTRA[DIST_SYM[d]];
  // Reused candidate buffers (up to 3 per position).
  const candL = new Int16Array(3);
  const candD = new Int16Array(3);
  for (let i = 0; i < n; i++) {
    const c = costs[i];
    if (c === Infinity) continue;
    // Literal edge.
    const lc = c + llCost[data[i]];
    if (lc < costs[i + 1]) {
      costs[i + 1] = lc;
      choice[i + 1] = 0;
    }
    // Gather the match candidates for this position.
    let nc = 0;
    if (lengths[i] >= 3) {
      candL[nc] = lengths[i];
      candD[nc] = dists[i];
      nc++;
    }
    if (lengths2[i] >= 3 && (lengths2[i] !== lengths[i] || dists2[i] !== dists[i])) {
      candL[nc] = lengths2[i];
      candD[nc] = dists2[i];
      nc++;
    }
    if (lengths3[i] >= 3 && (lengths3[i] !== lengths[i] || dists3[i] !== dists[i]) && (lengths3[i] !== lengths2[i] || dists3[i] !== dists2[i])) {
      candL[nc] = lengths3[i];
      candD[nc] = dists3[i];
      nc++;
    }
    // Prune dominated candidates: (l1, d1) is dominated by (l2, d2) when
    // l2 >= l1 and distCost[d2] <= distCost[d1] — the dominating candidate
    // is at least as cheap at every length.
    for (let a = 0; a < nc; a++) {
      if (candL[a] === 0) continue;
      for (let b = 0; b < nc; b++) {
        if (a === b || candL[b] === 0) continue;
        if (candL[b] >= candL[a] && distCost[candD[b]] <= distCost[candD[a]]) {
          candL[a] = 0;
          break;
        }
      }
    }
    // Match edges for each surviving candidate: every length where the
    // (symbol, extra-bit count) changes, plus the longest length itself.
    for (let a = 0; a < nc; a++) {
      const ml = candL[a];
      if (ml === 0) continue;
      const base = c + distCost[candD[a]];
      let last = 0;
      for (let k = 0; k < LEN_BOUNDARY.length; k++) {
        const l = LEN_BOUNDARY[k];
        if (l > ml) break;
        last = l;
        const ncost = base + lenCost[l];
        if (ncost < costs[i + l]) {
          costs[i + l] = ncost;
          choice[i + l] = l;
          choiceDist[i + l] = candD[a];
        }
      }
      if (last !== ml) {
        const ncost = base + lenCost[ml];
        if (ncost < costs[i + ml]) {
          costs[i + ml] = ncost;
          choice[i + ml] = ml;
          choiceDist[i + ml] = candD[a];
        }
      }
    }
  }
  // Backtrack from the end.
  const isLit = [];
  const val = [];
  const dist = [];
  let j = n;
  while (j > 0) {
    const l = choice[j];
    if (l === 0) {
      isLit.push(1);
      val.push(data[j - 1]);
      dist.push(0);
      j--;
    } else {
      isLit.push(0);
      val.push(l);
      dist.push(choiceDist[j]);
      j -= l;
    }
  }
  isLit.reverse();
  val.reverse();
  dist.reverse();
  return {
    isLit: Uint8Array.from(isLit),
    val: Uint16Array.from(val),
    dist: Uint16Array.from(dist),
    bits: costs[n],
  };
}

// Symbol frequencies of a parse (literal/length and distance alphabets).
// Adds the end-of-block symbol once.
function countFreq(seq) {
  const llFreq = new Int32Array(288);
  const dFreq = new Int32Array(32);
  const m = seq.isLit.length;
  for (let i = 0; i < m; i++) {
    if (seq.isLit[i]) llFreq[seq.val[i]]++;
    else {
      llFreq[LEN_SYM[seq.val[i]]]++;
      dFreq[DIST_SYM[seq.dist[i]]]++;
    }
  }
  llFreq[256]++;
  return { llFreq, dFreq };
}

// Entropy bit estimate of a frequency table (Huffman is within ~1 bit/symbol
// of entropy; good enough to compare candidate blocks).
function entropyBits(freq) {
  let total = 0;
  for (let i = 0; i < freq.length; i++) total += freq[i];
  if (total === 0) return 0;
  let bits = 0;
  const invTotal = 1 / total;
  for (let i = 0; i < freq.length; i++) {
    const f = freq[i];
    if (f) bits += f * -Math.log2(f * invTotal);
  }
  return bits;
}

// Cost (in bits) of encoding symbols [a, b) of the sequence as one block,
// using prefix frequency snapshots at candidate split points.
function blockCostApprox(snaps, a, b) {
  const fa = snaps[a];
  const fb = snaps[b];
  let llTotal = 0;
  let dTotal = 0;
  let llDistinct = 0;
  let dDistinct = 0;
  let llBits = 0;
  let dBits = 0;
  for (let i = 0; i < 288; i++) {
    const f = fb[i] - fa[i];
    if (f) {
      llTotal += f;
      llDistinct++;
    }
  }
  for (let i = 0; i < 32; i++) {
    const f = fb[288 + i] - fa[288 + i];
    if (f) {
      dTotal += f;
      dDistinct++;
    }
  }
  // End-of-block symbol belongs to the block.
  llTotal += 1;
  llDistinct += fb[256] - fa[256] === 0 ? 1 : 0;
  const invLl = 1 / llTotal;
  const invD = dTotal ? 1 / dTotal : 0;
  for (let i = 0; i < 288; i++) {
    const f = fb[i] - fa[i] + (i === 256 ? 1 : 0);
    if (f) llBits += f * -Math.log2(f * invLl);
  }
  for (let i = 0; i < 32; i++) {
    const f = fb[288 + i] - fa[288 + i];
    if (f) dBits += f * -Math.log2(f * invD);
  }
  // 3 bits for BFINAL+BTYPE, plus a dynamic-header estimate: ~14 bits of
  // fixed header plus ~3 bits per distinct code-length entry.
  const header = 14 + 3 * (llDistinct + dDistinct);
  return llBits + dBits + header + 3;
}

// Greedy recursive block splitting over candidate split points (indices into
// the snapshot array). Appends [symStart, symEnd) block ranges to `out`.
function splitBlocks(snaps, step, a, b, depth, maxDepth, out) {
  const base = blockCostApprox(snaps, a, b);
  if (b - a < 2 * step || depth >= maxDepth) {
    out.push([a, b]);
    return;
  }
  let bestM = -1;
  let bestCost = base;
  for (let m = a + step; m < b; m += step) {
    const c = blockCostApprox(snaps, a, m) + blockCostApprox(snaps, m, b);
    if (c < bestCost - 32) {
      bestCost = c;
      bestM = m;
    }
  }
  if (bestM < 0) {
    out.push([a, b]);
    return;
  }
  splitBlocks(snaps, step, a, bestM, depth + 1, maxDepth, out);
  splitBlocks(snaps, step, bestM, b, depth + 1, maxDepth, out);
}

// Build the dynamic-header description for a block's code lengths.
// Returns {hlit, hdist, hclen, clLens, clRev, items, bits}.
function buildDynamicHeader(llLens, dLens) {
  let hlit = 29;
  while (hlit > 0 && llLens[256 + hlit] === 0) hlit--;
  let hdist = 29;
  while (hdist > 0 && dLens[hdist] === 0) hdist--;
  if (hdist < 0) hdist = 0;
  const combined = new Int16Array(257 + hlit + hdist + 1);
  combined.set(llLens.subarray(0, 257 + hlit), 0);
  combined.set(dLens.subarray(0, hdist + 1), 257 + hlit);
  // RLE the combined code lengths into code-length-code items.
  const items = [];
  let i = 0;
  const n = combined.length;
  while (i < n) {
    const v = combined[i];
    if (v === 0) {
      let run = 0;
      while (i + run < n && combined[i + run] === 0) run++;
      i += run;
      while (run >= 11) {
        const take = Math.min(run, 138);
        items.push([18, 7, take - 11]);
        run -= take;
      }
      if (run >= 3) {
        items.push([17, 3, run - 3]);
        run = 0;
      }
      while (run > 0) {
        items.push([0, 0, 0]);
        run--;
      }
    } else {
      let run = 0;
      while (i + run < n && combined[i + run] === v) run++;
      items.push([v, 0, 0]);
      i++;
      run--;
      while (run >= 3) {
        const take = Math.min(run, 6);
        items.push([16, 2, take - 3]);
        i += take;
        run -= take;
      }
      while (run > 0) {
        items.push([v, 0, 0]);
        i++;
        run--;
      }
    }
  }
  const clFreq = new Int32Array(19);
  for (const it of items) clFreq[it[0]]++;
  const clLens = lengthLimitedLengths(clFreq, 7);
  let hclen = 19;
  while (hclen > 4 && clLens[CL_ORDER[hclen - 1]] === 0) hclen--;
  const clCan = canonicalCodes(clLens);
  let bits = 5 + 5 + 4 + hclen * 3;
  for (const it of items) bits += clLens[it[0]] + it[1];
  return { hlit, hdist, hclen, clLens, clRev: clCan.revCodes, items, bits };
}

function writeDynamicHeader(bw, hdr) {
  bw.writeBits(hdr.hlit, 5);
  bw.writeBits(hdr.hdist, 5);
  bw.writeBits(hdr.hclen - 4, 4);
  for (let k = 0; k < hdr.hclen; k++) bw.writeBits(hdr.clLens[CL_ORDER[k]], 3);
  for (const it of hdr.items) {
    bw.writeCode(hdr.clRev[it[0]], hdr.clLens[it[0]]);
    if (it[1]) bw.writeBits(it[2], it[1]);
  }
}

// Encode one block of the sequence. Chooses fixed vs dynamic Huffman by
// exact bit cost. `isLast` sets BFINAL.
function encodeBlock(bw, seq, a, b, isLast, llLens, dLens) {
  // Data bits under fixed Huffman.
  let fixedBits = 0;
  for (let i = a; i < b; i++) {
    if (seq.isLit[i]) fixedBits += FIXED_LL_LEN[seq.val[i]];
    else fixedBits += FIXED_LL_LEN[LEN_SYM[seq.val[i]]] + LEN_EXTRA[LEN_SYM[seq.val[i]] - 257] + 5 + DIST_EXTRA[DIST_SYM[seq.dist[i]]];
  }
  fixedBits += 7; // end-of-block under fixed Huffman
  // Data bits under dynamic Huffman.
  let dynBits = 0;
  for (let i = a; i < b; i++) {
    if (seq.isLit[i]) dynBits += llLens[seq.val[i]];
    else dynBits += llLens[LEN_SYM[seq.val[i]]] + LEN_EXTRA[LEN_SYM[seq.val[i]] - 257] + dLens[DIST_SYM[seq.dist[i]]] + DIST_EXTRA[DIST_SYM[seq.dist[i]]];
  }
  dynBits += llLens[256];
  const hdr = buildDynamicHeader(llLens, dLens);
  const dynTotal = dynBits + hdr.bits;
  const useFixed = fixedBits + 3 <= dynTotal;
  bw.writeBits(isLast ? 1 : 0, 1);
  let llRev;
  let dRev;
  if (useFixed) {
    bw.writeBits(1, 2); // BTYPE 01
    const llCan = canonicalCodes(FIXED_LL_LEN);
    const dCan = canonicalCodes(FIXED_D_LEN);
    llRev = llCan.revCodes;
    dRev = dCan.revCodes;
    // Fixed code lengths, for the emit loop below.
    var llLenArr = FIXED_LL_LEN;
    var dLenArr = FIXED_D_LEN;
  } else {
    bw.writeBits(2, 2); // BTYPE 10
    writeDynamicHeader(bw, hdr);
    const llCan = canonicalCodes(llLens);
    const dCan = canonicalCodes(dLens);
    llRev = llCan.revCodes;
    dRev = dCan.revCodes;
    var llLenArr = llLens;
    var dLenArr = dLens;
  }
  for (let i = a; i < b; i++) {
    if (seq.isLit[i]) {
      bw.writeCode(llRev[seq.val[i]], llLenArr[seq.val[i]]);
    } else {
      const ls = LEN_SYM[seq.val[i]];
      bw.writeCode(llRev[ls], llLenArr[ls]);
      const le = LEN_EXTRA[ls - 257];
      if (le) bw.writeBits(seq.val[i] - LEN_BASE[ls - 257], le);
      const ds = DIST_SYM[seq.dist[i]];
      bw.writeCode(dRev[ds], dLenArr[ds]);
      const de = DIST_EXTRA[ds];
      if (de) bw.writeBits(seq.dist[i] - DIST_BASE[ds], de);
    }
  }
  bw.writeCode(llRev[256], llLenArr[256]);
}

// Full compression of one filtered stream. opts: {chain, iters, splitStep,
// splitDepth}. Returns the zlib stream (Uint8Array).
function compressDeflate(data, opts) {
  const n = data.length;
  if (n === 0) return new Uint8Array(0);
  const s = findMatches(data, opts.chain);
  const lengths = s.lengths;
  const dists = s.dists;
  const lengths2 = s.lengths2;
  const dists2 = s.dists2;
  const lengths3 = s.lengths3;
  const dists3 = s.dists3;
  // Iteration 1 costs are the fixed Huffman lengths.
  let llCost = new Float64Array(288);
  let dCost = new Float64Array(32).fill(5);
  for (let i = 0; i < 288; i++) llCost[i] = FIXED_LL_LEN[i];
  let seq = null;
  for (let it = 0; it < opts.iters; it++) {
    seq = optimalParse(data, lengths, dists, lengths2, dists2, lengths3, dists3, llCost, dCost);
    const freq = countFreq(seq);
    const llLens = lengthLimitedLengths(freq.llFreq, 15);
    const dLens = lengthLimitedLengths(freq.dFreq, 15);
    llCost = new Float64Array(288);
    dCost = new Float64Array(32);
    for (let i = 0; i < 288; i++) llCost[i] = llLens[i] ? llLens[i] : 15;
    for (let i = 0; i < 32; i++) dCost[i] = dLens[i] ? dLens[i] : 15;
  }
  const m = seq.isLit.length;
  // Block splitting (greedy, over candidate split points).
  let blocks = [[0, m]];
  if (opts.splitStep > 0 && m > 4 * opts.splitStep) {
    // Prefix frequency snapshots at candidate split points: snaps[k] holds
    // the frequencies of symbols [0, k*step); the final snapshot covers
    // [0, m). Candidate k maps to symbol index min(k*step, m).
    const snaps = [];
    const cur = new Int32Array(320);
    snaps.push(cur.slice());
    let covered = 0;
    let next = opts.splitStep;
    for (let i = 0; i < m; i++) {
      if (seq.isLit[i]) cur[seq.val[i]]++;
      else {
        cur[LEN_SYM[seq.val[i]]]++;
        cur[288 + DIST_SYM[seq.dist[i]]]++;
      }
      if (i + 1 === next) {
        snaps.push(cur.slice());
        covered = i + 1;
        next += opts.splitStep;
      }
    }
    if (covered < m) snaps.push(cur.slice());
    const candIdx = snaps.length - 1;
    const ranges = [];
    splitBlocks(snaps, 1, 0, candIdx, 0, opts.splitDepth, ranges);
    blocks = ranges
      .map(([a, b]) => [a * opts.splitStep, Math.min(b * opts.splitStep, m)])
      .filter(([a, b]) => b > a);
    if (blocks.length === 0) blocks = [[0, m]];
  }
  // Encode.
  const bw = new BitWriter();
  for (let bi = 0; bi < blocks.length; bi++) {
    const [a, b] = blocks[bi];
    const isLast = bi === blocks.length - 1;
    if (a >= b) continue;
    // Per-block frequencies for the exact fixed-vs-dynamic choice.
    const llFreq = new Int32Array(288);
    const dFreq = new Int32Array(32);
    for (let i = a; i < b; i++) {
      if (seq.isLit[i]) llFreq[seq.val[i]]++;
      else {
        llFreq[LEN_SYM[seq.val[i]]]++;
        dFreq[DIST_SYM[seq.dist[i]]]++;
      }
    }
    llFreq[256]++;
    if (dFreq.every((v) => v === 0)) dFreq[0] = 1; // a dynamic block needs a dist code
    const llLens = lengthLimitedLengths(llFreq, 15);
    const dLens = lengthLimitedLengths(dFreq, 15);
    encodeBlock(bw, seq, a, b, isLast, llLens, dLens);
  }
  const deflateBytes = bw.finish();
  // zlib wrapper: 0x78 0x9C header + deflate + Adler-32.
  const out = new Uint8Array(deflateBytes.length + 6);
  out[0] = 0x78;
  out[1] = 0x9c;
  out.set(deflateBytes, 2);
  const ad = adler32(data);
  out[out.length - 4] = (ad >>> 24) & 0xff;
  out[out.length - 3] = (ad >>> 16) & 0xff;
  out[out.length - 2] = (ad >>> 8) & 0xff;
  out[out.length - 1] = ad & 0xff;
  return out;
}

// ---------------------------------------------------------------------------
// Fast compressor-cost estimator.
//
// A greedy LZ77 parse (hash chains, short chain limit) collects symbol
// frequencies; the bit estimate is the entropy of those frequencies plus
// the raw extra bits of lengths/distances. It tracks the true DEFLATE size
// closely enough to rank filter strategies and palette orderings, at a
// fraction of the cost of a full compression pass.
// ---------------------------------------------------------------------------

const EST_HEAD = new Int32Array(32768);
let EST_PREV = new Int32Array(1 << 20);

function estimateBits(data) {
  const n = data.length;
  if (n === 0) return 0;
  if (EST_PREV.length < n) EST_PREV = new Int32Array(n);
  const head = EST_HEAD;
  const prev = EST_PREV;
  head.fill(-1);
  const llFreq = new Int32Array(288);
  const dFreq = new Int32Array(32);
  let extraBits = 0;
  let i = 0;
  while (i < n) {
    let bestLen = 0;
    let bestDist = 0;
    let bestVerified = false;
    if (i + 2 < n) {
      const h = hash3(data, i);
      let p = head[h];
      let steps = 0;
      const maxLen = n - i > 258 ? 258 : n - i;
      // Chain 128: a short chain (8) misses the row-distance matches that
      // make unfiltered streams compressible, and mis-ranks filter 0 as the
      // worst strategy when it is in fact the best. 128 costs little more
      // (the parse skips over matched regions) and ranks correctly.
      while (p >= 0 && steps < 128) {
        steps++;
        const d = i - p;
        if (d > 32768) break;
        if (bestLen < maxLen && data[p + bestLen] === data[i + bestLen]) {
          const start = d === bestDist && bestVerified ? bestLen : 0;
          let l = start;
          while (l < maxLen && data[p + l] === data[i + l]) l++;
          if (l > bestLen) {
            bestLen = l;
            bestDist = d;
            bestVerified = true;
            if (l >= maxLen) break;
          }
        }
        p = prev[p];
      }
      const end = i + (bestLen > 1 ? bestLen : 1);
      const insertEnd = end > n - 2 ? n - 2 : end;
      for (let j = i; j < insertEnd; j++) {
        const hj = hash3(data, j);
        prev[j] = head[hj];
        head[hj] = j;
      }
    }
    if (bestLen >= 3) {
      const ls = LEN_SYM[bestLen];
      llFreq[ls]++;
      dFreq[DIST_SYM[bestDist]]++;
      extraBits += LEN_EXTRA[ls - 257] + DIST_EXTRA[DIST_SYM[bestDist]];
      i += bestLen;
    } else {
      llFreq[data[i]]++;
      i++;
    }
  }
  llFreq[256]++;
  let bits = entropyBits(llFreq) + entropyBits(dFreq) + extraBits;
  // Dynamic-header allowance (roughly constant across candidates).
  bits += 200;
  return bits;
}

// ---------------------------------------------------------------------------
// PNG codec: decode to RGBA, filter, write.
// ---------------------------------------------------------------------------

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

// Decode a PNG (any accepted colour type, bit depth 8, no interlace) to RGBA.
function decodePng(bytes) {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  if (bytes.length < 8) throw new Error('png too short');
  let at = 8;
  let header = null;
  let palette = null;
  let trns = null;
  const idat = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) throw new Error('bad CRC in ' + type);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), depth: data[8], colourType: data[9], interlace: data[12] };
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') ended = true;
  }
  if (!header || !ended || idat.length === 0) throw new Error('incomplete png');
  const { width, height, colourType } = header;
  const channels = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[colourType];
  const stride = width * channels;
  const expected = height * (stride + 1);
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: expected + 1 });
  if (raw.length !== expected) throw new Error('inflate length mismatch');
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= channels ? samples[o + i - channels] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) {
        samples[o + i] = raw[src + i] + (((i >= channels ? samples[o + i - channels] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
      }
    } else if (ft === 4) {
      for (let i = 0; i < stride; i++) {
        const a = i >= channels ? samples[o + i - channels] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= channels ? samples[p + i - channels] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    } else throw new Error('bad filter ' + ft);
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s + 1];
      rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3];
      lut[e * 4 + 1] = palette[e * 3 + 1];
      lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      rgba[d] = lut[e * 4];
      rgba[d + 1] = lut[e * 4 + 1];
      rgba[d + 2] = lut[e * 4 + 2];
      rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { width, height, rgba };
}

// Filter one row (type 0..4) into out.
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    if (prev === null) out.set(cur);
    else for (let i = 0; i < n; i++) out[i] = cur[i] - prev[i];
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

function rowEntropy(row) {
  const hist = new Int32Array(256);
  for (let i = 0; i < row.length; i++) hist[row[i]]++;
  const n = row.length;
  let e = 0;
  for (let i = 0; i < 256; i++) {
    const f = hist[i];
    if (f) e -= f * Math.log2(f / n);
  }
  return e;
}

// Filter a whole image's samples with a per-row strategy:
// 'minsum' | 'minent' | 0 | 1 | 2 | 3 | 4. Returns the filtered stream
// (filter byte + row bytes per row).
function filterImage(samples, width, height, bpp, choose) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = [];
  const needTrials = choose === 'minsum' || choose === 'minent';
  if (needTrials) for (let t = 0; t < 5; t++) trial.push(new Uint8Array(stride));
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const o = y * (stride + 1);
    if (!needTrials) {
      filterRow(choose, cur, prev, bpp, raw.subarray(o + 1, o + 1 + stride));
      raw[o] = choose;
    } else {
      let bestType = 0;
      let bestScore = Infinity;
      for (let t = 0; t < 5; t++) {
        filterRow(t, cur, prev, bpp, trial[t]);
        const sc = choose === 'minsum' ? signedSum(trial[t]) : rowEntropy(trial[t]);
        if (sc < bestScore) {
          bestScore = sc;
          bestType = t;
        }
      }
      raw.set(trial[bestType], o + 1);
      raw[o] = bestType;
    }
  }
  return raw;
}

// Per-row filter choice driven by the compressor-cost estimator: for each
// row, every filter is tried and the one whose bytes compress cheapest
// (greedy LZ77 parse with fixed Huffman costs, matched against the rows
// already committed) wins. This beats the signed-sum/entropy heuristics,
// which ignore LZ77 matches entirely — they routinely pick worse filters
// than even the best single global filter. The hash table is shared across
// candidates and restored from a journal after each trial row.
function filterImageEst(samples, width, height, bpp) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const head = new Int32Array(32768).fill(-1);
  const prev = new Int32Array(height * (stride + 1));
  const journal = new Int32Array(stride * 2 + 16);
  const trial = [];
  for (let t = 0; t < 5; t++) trial.push(new Uint8Array(stride));
  let journalLen = 0;

  // Greedy-parse trial row `row` against the committed stream so far plus
  // positions inside the row itself, and return the fixed-Huffman bit cost.
  // The row's byte i sits at stream position base + i, where base = o + 1
  // (o is the row's filter byte). Insertions are journaled for rollback.
  function rowCost(row, base) {
    let bits = 0;
    let i = 0;
    const startJournal = journalLen;
    while (i < stride) {
      let bestLen = 0;
      let bestDist = 0;
      if (i + 2 < stride) {
        const h = ((row[i] << 10) ^ (row[i + 1] << 5) ^ row[i + 2]) & 0x7fff;
        let p = head[h];
        let steps = 0;
        const maxLen = stride - i > 258 ? 258 : stride - i;
        while (p >= 0 && steps < 16) {
          steps++;
          const d = base + i - p;
          if (d > 32768) break;
          const src = p < base ? raw[p] : row[p - base];
          if (bestLen < maxLen && src === row[i + bestLen]) {
            // Verify from byte 0 unless this is the same distance that
            // established bestLen (see findMatches for the same rule).
            const start = d === bestDist && bestLen > 0 ? bestLen : 0;
            let l = start;
            while (l < maxLen) {
              const a = p + l < base ? raw[p + l] : row[p + l - base];
              if (a !== row[i + l]) break;
              l++;
            }
            if (l > bestLen) {
              bestLen = l;
              bestDist = d;
              if (l >= maxLen) break;
            }
          }
          p = prev[p];
        }
        // Insert positions i..i+bestLen (or just i) into the hash table.
        const end = i + (bestLen > 1 ? bestLen : 1);
        const insertEnd = end > stride - 2 ? stride - 2 : end;
        for (let j = i; j < insertEnd; j++) {
          const hj = ((row[j] << 10) ^ (row[j + 1] << 5) ^ row[j + 2]) & 0x7fff;
          journal[journalLen++] = hj;
          journal[journalLen++] = head[hj];
          prev[base + j] = head[hj];
          head[hj] = base + j;
        }
      }
      if (bestLen >= 3) {
        bits += FIXED_LEN_COST[bestLen] + FIXED_DIST_COST[bestDist];
        i += bestLen;
      } else {
        bits += row[i] < 144 ? 8 : 9;
        i++;
      }
    }
    // Roll back this trial's hash-table insertions.
    for (let k = journalLen - 1; k >= startJournal; k -= 2) head[journal[k - 1]] = journal[k];
    journalLen = startJournal;
    return bits;
  }

  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prevRow = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const o = y * (stride + 1);
    const base = o + 1;
    let bestType = 0;
    let bestCost = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prevRow, bpp, trial[t]);
      const c = rowCost(trial[t], base);
      if (c < bestCost) {
        bestCost = c;
        bestType = t;
      }
    }
    raw.set(trial[bestType], base);
    raw[o] = bestType;
    // Commit the chosen row: insert all its positions into the hash table.
    const row = raw.subarray(base, base + stride);
    for (let j = 0; j + 2 < stride; j++) {
      const hj = ((row[j] << 10) ^ (row[j + 1] << 5) ^ row[j + 2]) & 0x7fff;
      prev[base + j] = head[hj];
      head[hj] = base + j;
    }
  }
  return raw;
}

// Write a PNG file: chunks IHDR, PLTE (type 3 only), tRNS, IDAT, IEND.
function writePng(file, colourType, palette, trns, zlibStream) {
  const chunks = [];
  const ihdr = new Uint8Array(13);
  const v = new DataView(ihdr.buffer);
  v.setUint32(0, W);
  v.setUint32(4, H);
  ihdr[8] = 8;
  ihdr[9] = colourType;
  chunks.push(['IHDR', ihdr]);
  if (palette) chunks.push(['PLTE', palette]);
  if (trns) chunks.push(['tRNS', trns]);
  chunks.push(['IDAT', zlibStream]);
  chunks.push(['IEND', new Uint8Array(0)]);
  let size = 8;
  for (const [, d] of chunks) size += 12 + d.length;
  const out = new Uint8Array(size);
  const ov = new DataView(out.buffer);
  out.set([137, 80, 78, 71, 13, 10, 26, 10], 0);
  let at = 8;
  for (const [type, data] of chunks) {
    ov.setUint32(at, data.length);
    out[at + 4] = type.charCodeAt(0);
    out[at + 5] = type.charCodeAt(1);
    out[at + 6] = type.charCodeAt(2);
    out[at + 7] = type.charCodeAt(3);
    out.set(data, at + 8);
    ov.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  writeFileSync(file, out);
  return out.length;
}

// ---------------------------------------------------------------------------
// Colour analysis and colour-form reduction
// ---------------------------------------------------------------------------

function analyse(rgba) {
  const n = W * H;
  let isGrey = true;
  let isOpaque = true;
  let hasPartialAlpha = false;
  const transparentRGB = new Set();
  const map = new Map();
  let tooMany = false;
  for (let i = 0; i < n; i++) {
    const o = i * 4;
    const r = rgba[o];
    const g = rgba[o + 1];
    const b = rgba[o + 2];
    const a = rgba[o + 3];
    if (r !== g || g !== b) isGrey = false;
    if (a !== 255) {
      isOpaque = false;
      if (a === 0) transparentRGB.add((r << 16) | (g << 8) | b);
      else hasPartialAlpha = true;
    }
    if (!tooMany) {
      const key = (r << 24) | (g << 16) | (b << 8) | a;
      const c = map.get(key);
      if (c === undefined) {
        map.set(key, 1);
        if (map.size > 256) {
          tooMany = true;
          map.clear();
        }
      } else map.set(key, c + 1);
    }
  }
  return { isGrey, isOpaque, hasPartialAlpha, transparentRGB, palette: tooMany ? null : map };
}

function toRGB(rgba) {
  const n = W * H;
  const rgb = new Uint8Array(n * 3);
  for (let i = 0, s = 0, d = 0; i < n; i++, s += 4, d += 3) {
    rgb[d] = rgba[s];
    rgb[d + 1] = rgba[s + 1];
    rgb[d + 2] = rgba[s + 2];
  }
  return rgb;
}

function buildForms(rgba, an) {
  const forms = [];
  forms.push({ name: 'rgba', samples: rgba, bpp: 4, colourType: 6, palette: null, trns: null });
  if (an.isOpaque) {
    forms.push({ name: 'rgb', samples: toRGB(rgba), bpp: 3, colourType: 2, palette: null, trns: null });
  } else if (!an.hasPartialAlpha && an.transparentRGB.size === 1) {
    const key = [...an.transparentRGB][0];
    const trns = new Uint8Array(6);
    trns[1] = (key >> 16) & 0xff;
    trns[3] = (key >> 8) & 0xff;
    trns[5] = key & 0xff;
    forms.push({ name: 'rgb-trns', samples: toRGB(rgba), bpp: 3, colourType: 2, palette: null, trns });
  }
  if (an.isGrey) {
    const n = W * H;
    if (an.isOpaque) {
      const grey = new Uint8Array(n);
      for (let i = 0; i < n; i++) grey[i] = rgba[i * 4];
      forms.push({ name: 'grey', samples: grey, bpp: 1, colourType: 0, palette: null, trns: null });
    } else if (!an.hasPartialAlpha && an.transparentRGB.size === 1) {
      const key = [...an.transparentRGB][0];
      const g = (key >> 16) & 0xff;
      const grey = new Uint8Array(n);
      for (let i = 0; i < n; i++) grey[i] = rgba[i * 4];
      const trns = new Uint8Array(2);
      trns[1] = g;
      forms.push({ name: 'grey-trns', samples: grey, bpp: 1, colourType: 0, palette: null, trns });
    } else {
      const ga = new Uint8Array(n * 2);
      for (let i = 0, s = 0, d = 0; i < n; i++, s += 4, d += 2) {
        ga[d] = rgba[s];
        ga[d + 1] = rgba[s + 3];
      }
      forms.push({ name: 'grey-alpha', samples: ga, bpp: 2, colourType: 4, palette: null, trns: null });
    }
  }
  if (an.palette) {
    forms.push({ name: 'palette', paletteForm: true, paletteMap: an.palette, bpp: 1, colourType: 3, palette: null, trns: null });
  }
  return forms;
}

// Palette orderings: first occurrence, frequency, luminance, greedy
// nearest-neighbour in RGB space (from the most frequent colour).
function paletteOrderings(map) {
  const keys = [...map.keys()];
  const orderings = [{ name: 'first', keys }];
  const byFreq = [...keys].sort((a, b) => (map.get(b) - map.get(a)) || (a - b));
  orderings.push({ name: 'freq', keys: byFreq });
  const lum = (k) => 0.299 * ((k >> 24) & 0xff) + 0.587 * ((k >> 16) & 0xff) + 0.114 * ((k >> 8) & 0xff);
  const byLum = [...keys].sort((a, b) => (lum(a) - lum(b)) || (a - b));
  orderings.push({ name: 'lum', keys: byLum });
  const nn = [];
  const remaining = new Set(keys);
  let cur = byFreq[0];
  nn.push(cur);
  remaining.delete(cur);
  while (remaining.size > 0) {
    const cr = (cur >> 24) & 0xff;
    const cg = (cur >> 16) & 0xff;
    const cb = (cur >> 8) & 0xff;
    const ca = cur & 0xff;
    let bestK = 0;
    let bestD = Infinity;
    for (const k of remaining) {
      const dr = ((k >> 24) & 0xff) - cr;
      const dg = ((k >> 16) & 0xff) - cg;
      const db = ((k >> 8) & 0xff) - cb;
      const da = (k & 0xff) - ca;
      const d = dr * dr + dg * dg + db * db + da * da;
      if (d < bestD) {
        bestD = d;
        bestK = k;
      }
    }
    nn.push(bestK);
    remaining.delete(bestK);
    cur = bestK;
  }
  orderings.push({ name: 'nn', keys: nn });
  return orderings;
}

function buildPalette(map, keys, rgba) {
  const idx = new Map();
  for (let i = 0; i < keys.length; i++) idx.set(keys[i], i);
  const n = W * H;
  const samples = new Uint8Array(n);
  for (let i = 0; i < n; i++) {
    const o = i * 4;
    const key = (rgba[o] << 24) | (rgba[o + 1] << 16) | (rgba[o + 2] << 8) | rgba[o + 3];
    samples[i] = idx.get(key);
  }
  const palette = new Uint8Array(keys.length * 3);
  const alphas = new Uint8Array(keys.length);
  let lastNonOpaque = -1;
  for (let i = 0; i < keys.length; i++) {
    const k = keys[i];
    palette[i * 3] = (k >> 24) & 0xff;
    palette[i * 3 + 1] = (k >> 16) & 0xff;
    palette[i * 3 + 2] = (k >> 8) & 0xff;
    const a = k & 0xff;
    alphas[i] = a;
    if (a < 255) lastNonOpaque = i;
  }
  const trns = lastNonOpaque >= 0 ? alphas.subarray(0, lastNonOpaque + 1) : null;
  return { samples, palette, trns };
}

function formOverhead(form) {
  return 45 + (form.palette ? 12 + form.palette.length : 0) + (form.trns ? 12 + form.trns.length : 0);
}

// ---------------------------------------------------------------------------
// Effort tiers, allocated by estimated output size (small-scale instances
// earn far more points per saved byte, so they get the deepest search).
// ---------------------------------------------------------------------------

const TIERS = [
  { maxZ6: 25000, chain: 128, iters: 4, splitStep: 1024, splitDepth: 4, strategies: ['minsum', 'minent', 'est', 4, 2, 1, 0], topK: 1, orderings: 2, orderTop: 1 },
  { maxZ6: 80000, chain: 128, iters: 4, splitStep: 1024, splitDepth: 4, strategies: ['minsum', 'minent', 'est', 4, 2, 1, 0], topK: 1, orderings: 2, orderTop: 1 },
  { maxZ6: 130000, chain: 128, iters: 4, splitStep: 1024, splitDepth: 4, strategies: ['minsum', 'minent', 'est', 4, 2, 0], topK: 1, orderings: 2, orderTop: 1 },
  { maxZ6: Infinity, chain: 128, iters: 3, splitStep: 2048, splitDepth: 3, strategies: ['minsum', 'minent', 'est', 0], topK: 1, orderings: 1, orderTop: 1 },
];

// Fully compress one colour form: build the tier's filter strategies, rank
// them with the estimator, run the DEFLATE engine on the best `topK`.
// Returns {total, zlib, form}.
function processForm(form, tier) {
  const strategies = [];
  for (const s of tier.strategies) {
    let stream;
    let est;
    if (s === 'minsum' && form.quickStream) {
      stream = form.quickStream;
      est = form.quickEst;
    } else if (s === 'est') {
      stream = filterImageEst(form.samples, W, H, form.bpp);
      est = estimateBits(stream);
    } else {
      stream = filterImage(form.samples, W, H, form.bpp, s);
      est = estimateBits(stream);
    }
    strategies.push({ stream, est });
  }
  strategies.sort((a, b) => a.est - b.est);
  const deflateOpts = { chain: tier.chain, iters: tier.iters, splitStep: tier.splitStep, splitDepth: tier.splitDepth };
  let best = null;
  for (const cand of strategies.slice(0, tier.topK)) {
    const zlib = compressDeflate(cand.stream, deflateOpts);
    const total = zlib.length + form.overhead;
    if (!best || total < best.total) best = { total, zlib, form };
  }
  return best;
}

function processImage(id) {
  const bytes = readFileSync(INPUT_DIR + '/' + id + '/image.png');
  const { width, height, rgba } = decodePng(new Uint8Array(bytes));
  if (width !== W || height !== H) throw new Error(id + ': unexpected size ' + width + 'x' + height);
  const an = analyse(rgba);
  const forms = buildForms(rgba, an);
  // Quick form ranking: zlib level 6 over the minimum-sum filtered stream.
  for (const f of forms) {
    if (f.paletteForm) {
      const built = buildPalette(an.palette, [...an.palette.keys()], rgba);
      f.samples = built.samples;
      f.palette = built.palette;
      f.trns = built.trns;
    }
    f.quickStream = filterImage(f.samples, W, H, f.bpp, 'minsum');
    f.quickEst = estimateBits(f.quickStream);
    f.overhead = formOverhead(f);
    f.z6 = deflateSync(f.quickStream, { level: 6 }).length + f.overhead;
  }
  forms.sort((a, b) => a.z6 - b.z6);
  const tier = TIERS.find((t) => forms[0].z6 <= t.maxZ6);
  let best = null;
  for (let fi = 0; fi < forms.length; fi++) {
    const f = forms[fi];
    if (fi > 0 && f.z6 > forms[0].z6 * 1.08) break;
    if (f.paletteForm) {
      const orderings = paletteOrderings(an.palette).slice(0, tier.orderings);
      const ranked = [];
      for (const o of orderings) {
        const built = buildPalette(an.palette, o.keys, rgba);
        const stream = filterImage(built.samples, W, H, 1, 'minsum');
        ranked.push({ built, stream, est: estimateBits(stream) });
      }
      ranked.sort((a, b) => a.est - b.est);
      for (const r of ranked.slice(0, tier.orderTop)) {
        const form = {
          name: 'palette',
          samples: r.built.samples,
          bpp: 1,
          colourType: 3,
          palette: r.built.palette,
          trns: r.built.trns,
          quickStream: r.stream,
          quickEst: r.est,
        };
        form.overhead = formOverhead(form);
        const cand = processForm(form, tier);
        if (!best || cand.total < best.total) best = cand;
      }
    } else {
      const cand = processForm(f, tier);
      if (!best || cand.total < best.total) best = cand;
    }
  }
  return best;
}

function main() {
  for (const id of IDS) {
    const best = processImage(id);
    mkdirSync(OUTPUT_DIR + '/' + id, { recursive: true });
    writePng(
      OUTPUT_DIR + '/' + id + '/image.png',
      best.form.colourType,
      best.form.palette || null,
      best.form.trns || null,
      best.zlib,
    );
  }
}

main();

// Test hooks (harmless when run as a script; lets the dev harness import the
// compressor for round-trip checks).
export { compressDeflate, estimateBits, decodePng, filterImage, writePng, lengthLimitedLengths, canonicalCodes, findMatches, optimalParse, countFreq, buildDynamicHeader, analyse, buildForms, paletteOrderings, buildPalette, filterImageEst };
