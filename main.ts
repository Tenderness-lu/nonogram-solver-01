// Nonogram solver: exact line propagation (DP per line) + cell-trial probing
// + cell-branching DFS.  Original implementation.
// Deterministic: all search is budgeted by counted work (line analyses), never
// by the clock, randomness or the environment, so two runs write identical
// bytes.
//
// Usage: MAKEFUN_INPUT_DIR=<dir> MAKEFUN_OUTPUT_DIR=<dir> node main.ts
// Defaults match the grader: /input and /output.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Work accounting.  Every line analysis counts as one unit of work; the
// solver stops a puzzle (and, at the global cap, the whole set) when its
// budget is spent.  This bounds wall time deterministically.
// ---------------------------------------------------------------------------

let workUsed = 0;
let workCap = Infinity;

class BudgetOut extends Error {}

// ---------------------------------------------------------------------------
// Line analysis
//
// For one line of length L with block clues, work out which cells every
// placement consistent with the known cells agrees on, and how many such
// placements there are (capped).  Two capped-count DP tables are used:
//
//   fwd[j][i] = ways to place the first j blocks inside cells [0, i)
//   bwd[j][i] = ways to place blocks j..k-1 inside cells [i, L)
//
// Counts are capped at COUNT_CAP: capping preserves the >0 test (feasibility)
// while giving a usable size estimate.
// ---------------------------------------------------------------------------

const LMAX = 128;
const KMAX = 64;
const COUNT_CAP = 100000;

const fwd = new Int32Array((KMAX + 1) * (LMAX + 1));
const bwd = new Int32Array((KMAX + 1) * (LMAX + 2));
const emptyPref = new Int32Array(LMAX + 1);
const filledPref = new Int32Array(LMAX + 1);
const fillMark = new Int32Array(LMAX + 1);
const lineBuf = new Int8Array(LMAX);
const lineOut = new Int8Array(LMAX);

// Analyse `cells` (length L) against `clue` (block lengths).
// Writes the forced value of every cell into `out` (UNKNOWN when not forced).
// Returns the number of consistent placements (capped), or 0 on contradiction.
function analyzeLine(cells, clue, L, out) {
  if (++workUsed > workCap) throw new BudgetOut();
  const k = clue.length;
  const W = L + 1;
  const W2 = L + 2;

  emptyPref[0] = 0;
  filledPref[0] = 0;
  for (let i = 0; i < L; i++) {
    emptyPref[i + 1] = emptyPref[i] + (cells[i] === EMPTY ? 1 : 0);
    filledPref[i + 1] = filledPref[i] + (cells[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => emptyPref[b] - emptyPref[a] === 0;

  // fwd[0][i]: 1 when cells [0, i) hold no filled cell.
  fwd[0] = 1;
  for (let i = 1; i <= L; i++) fwd[i] = cells[i - 1] !== FILLED ? fwd[i - 1] : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const row = j * W;
    const prev = (j - 1) * W;
    fwd[row] = 0;
    for (let i = 1; i <= L; i++) {
      let v = 0;
      // Cell i-1 left empty: first j blocks already fit in [0, i-1).
      if (cells[i - 1] !== FILLED) v = fwd[row + i - 1];
      // Block j-1 ends exactly at i-1, occupying [i-len, i).
      const s = i - len;
      if (s >= 0 && noEmpty(s, i)) {
        let left;
        if (j === 1) left = fwd[s];
        else left = s >= 1 && cells[s - 1] !== FILLED ? fwd[prev + s - 1] : 0;
        v += left;
        if (v > COUNT_CAP) v = COUNT_CAP;
      }
      fwd[row + i] = v;
    }
  }
  const total = fwd[k * W + L];
  if (total === 0) return 0;

  // bwd[k][i]: 1 when cells [i, L) hold no filled cell.
  bwd[k * W2 + L] = 1;
  for (let i = L - 1; i >= 0; i--) {
    bwd[k * W2 + i] = cells[i] !== FILLED ? bwd[k * W2 + i + 1] : 0;
  }
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const row = j * W2;
    const next = (j + 1) * W2;
    bwd[row + L] = 0;
    for (let i = L - 1; i >= 0; i--) {
      let v = 0;
      // Cell i left empty: blocks j..k-1 fit in [i+1, L).
      if (cells[i] !== FILLED) v = bwd[row + i + 1];
      // Block j starts exactly at i, occupying [i, i+len).
      const e = i + len;
      if (e <= L && noEmpty(i, e)) {
        let right;
        if (j === k - 1) right = bwd[k * W2 + e];
        else right = e < L && cells[e] !== FILLED ? bwd[next + e + 1] : 0;
        v += right;
        if (v > COUNT_CAP) v = COUNT_CAP;
      }
      bwd[row + i] = v;
    }
  }

  // A cell can be empty when some split of the blocks leaves it out.
  // A cell can be filled when some block can cover it.
  for (let i = 0; i <= L; i++) fillMark[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      let left;
      if (j === 0) left = fwd[s];
      else left = s >= 1 && cells[s - 1] !== FILLED ? fwd[j * W + s - 1] : 0;
      if (!left) continue;
      const e = s + len;
      let right;
      if (j === k - 1) right = bwd[k * W2 + e];
      else right = e < L && cells[e] !== FILLED ? bwd[(j + 1) * W2 + e + 1] : 0;
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    const canFill = run > 0;
    let canEmpty = false;
    if (cells[c] !== FILLED) {
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W + c] > 0 && bwd[j * W2 + c + 1] > 0) {
          canEmpty = true;
          break;
        }
      }
    }
    if (!canFill && !canEmpty) return 0;
    out[c] = canFill && canEmpty ? UNKNOWN : canFill ? FILLED : EMPTY;
  }
  return total;
}

// ---------------------------------------------------------------------------
// Propagation to a fixed point over rows and columns, incremental: only
// lines flagged dirty are (re-)analysed.  `rowDirty` / `colDirty` are
// consumed (cleared as lines are processed).  Returns 'solved', 'stuck' or
// 'contradiction'.  Mutates `grid` in place.
// ---------------------------------------------------------------------------

function propagate(grid, W, H, rowClues, colClues, rowDirty, colDirty) {
  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      const base = y * W;
      for (let x = 0; x < W; x++) lineBuf[x] = grid[base + x];
      if (analyzeLine(lineBuf, rowClues[y], W, lineOut) === 0) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (lineOut[x] !== UNKNOWN && lineOut[x] !== lineBuf[x]) {
          grid[base + x] = lineOut[x];
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      for (let y = 0; y < H; y++) lineBuf[y] = grid[y * W + x];
      if (analyzeLine(lineBuf, colClues[x], H, lineOut) === 0) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (lineOut[y] !== UNKNOWN && lineOut[y] !== lineBuf[y]) {
          grid[y * W + x] = lineOut[y];
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return 'solved';
}

function allDirty(H, W) {
  return [new Uint8Array(H).fill(1), new Uint8Array(W).fill(1)];
}

function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

// ---------------------------------------------------------------------------
// Cell-trial probing: for each unknown cell, try it filled and empty (each
// trial propagated on a copy).  A value that contradicts is ruled out; the
// cells both trials agree on are set.  Repeats until a full pass moves
// nothing, the puzzle is solved, or the work budget is spent.  Returns
// 'solved', 'stuck' or 'contradiction'.  A pass that settles very little
// stops the probing early: probing is only worth it when it moves.
// ---------------------------------------------------------------------------

function probe(grid, W, H, rowClues, colClues) {
  const [rd0, cd0] = allDirty(H, W);
  let status = propagate(grid, W, H, rowClues, colClues, rd0, cd0);
  if (status !== 'stuck') return status;
  for (let pass = 0; pass < 8; pass++) {
    const unknownBefore = countUnknown(grid);
    let moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      const y = (cell / W) | 0;
      const x = cell % W;
      const gF = grid.slice();
      gF[cell] = FILLED;
      const rdF = new Uint8Array(H);
      const cdF = new Uint8Array(W);
      rdF[y] = 1;
      cdF[x] = 1;
      const stF = propagate(gF, W, H, rowClues, colClues, rdF, cdF);
      if (stF === 'solved') {
        grid.set(gF);
        return 'solved';
      }
      const gE = grid.slice();
      gE[cell] = EMPTY;
      const rdE = new Uint8Array(H);
      const cdE = new Uint8Array(W);
      rdE[y] = 1;
      cdE[x] = 1;
      const stE = propagate(gE, W, H, rowClues, colClues, rdE, cdE);
      if (stE === 'solved') {
        grid.set(gE);
        return 'solved';
      }
      if (stF === 'contradiction' && stE === 'contradiction') return 'contradiction';
      if (stF === 'contradiction' || stE === 'contradiction') {
        // The other value is forced; adopt that trial's whole grid.
        grid.set(stF === 'contradiction' ? gE : gF);
        moved = true;
        continue;
      }
      // Set the cells both trials agree on.
      const rd = new Uint8Array(H);
      const cd = new Uint8Array(W);
      let changed = false;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN && gF[i] !== UNKNOWN && gF[i] === gE[i]) {
          grid[i] = gF[i];
          rd[(i / W) | 0] = 1;
          cd[i % W] = 1;
          changed = true;
        }
      }
      if (changed) {
        if (propagate(grid, W, H, rowClues, colClues, rd, cd) === 'contradiction') {
          return 'contradiction';
        }
        moved = true;
      }
    }
    if (countUnknown(grid) === 0) return 'solved';
    const settled = unknownBefore - countUnknown(grid);
    // A pass that settles almost nothing is not worth repeating.
    if (!moved || settled < Math.max(4, unknownBefore >> 6)) return 'stuck';
  }
  return countUnknown(grid) === 0 ? 'solved' : 'stuck';
}

// ---------------------------------------------------------------------------
// Depth-first search: branch on the first unknown cell of the line (row or
// column) with the fewest unknown cells; propagate at every node.  Work
// budgeted (BudgetOut).  Returns a solved grid or null.
// ---------------------------------------------------------------------------

function branchCell(grid, W, H) {
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    const base = y * W;
    for (let x = 0; x < W; x++) {
      if (grid[base + x] === UNKNOWN) {
        n++;
        if (first < 0) first = base + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
      if (n <= 1) return best;
    }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
      if (n <= 1) return best;
    }
  }
  return best;
}

function dfs(grid, W, H, rowClues, colClues) {
  const [rd, cd] = allDirty(H, W);
  const status = propagate(grid, W, H, rowClues, colClues, rd, cd);
  if (status === 'contradiction') return null;
  if (status === 'solved') return grid;
  const cell = branchCell(grid, W, H);
  if (cell < 0) return null;
  for (const v of [FILLED, EMPTY]) {
    const g = grid.slice();
    g[cell] = v;
    const solved = dfs(g, W, H, rowClues, colClues);
    if (solved !== null) return solved;
  }
  return null;
}

// Work budgets (line analyses).  Small puzzles get a generous budget, medium
// a larger one, large ones a bounded attempt: they are usually out of reach
// of cell search, so the budget fails fast instead of eating the set's time.
function workBudgetFor(cells) {
  if (cells <= 900) return 120000;
  if (cells <= 2500) return 200000;
  return 120000;
}

// Global work cap across the whole set (line analyses).
const GLOBAL_WORK_CAP = 700000;

// ---------------------------------------------------------------------------
// Puzzle I/O
// ---------------------------------------------------------------------------

function parsePuzzle(text) {
  const raw = text.split('\n').map((s) => s.replace(/\r$/, ''));
  const [width, height] = raw[0].trim().split(/\s+/).map(Number);
  const parseClue = (s) => {
    const t = s.trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) rows.push(parseClue(raw[1 + y] ?? '0'));
  for (let x = 0; x < width; x++) cols.push(parseClue(raw[1 + height + x] ?? '0'));
  return { width, height, rows, cols };
}

function solvePuzzle(puzzle, globalLeft) {
  const { width: W, height: H, rows, cols } = puzzle;
  const grid = new Int8Array(W * H);
  const budget = Math.min(workBudgetFor(W * H), globalLeft);
  workUsed = 0;
  workCap = budget;
  let solvedGrid = null;
  let solved = false;
  try {
    const status = probe(grid, W, H, rows, cols);
    if (status === 'solved') {
      solvedGrid = grid;
      solved = true;
    } else if (status === 'stuck') {
      const s = dfs(grid.slice(), W, H, rows, cols);
      if (s !== null) {
        solvedGrid = s;
        solved = true;
      }
    }
  } catch (e) {
    if (!(e instanceof BudgetOut)) throw e;
  }
  // Fallback: the probed grid (whatever propagation + probing settled),
  // unknowns left empty.  It is always a valid-format grid.
  if (!solved) solvedGrid = grid;
  return { grid: solvedGrid, solved, work: workUsed };
}

function gridText(grid, W, H) {
  const lines = [];
  for (let y = 0; y < H; y++) {
    let s = '';
    for (let x = 0; x < W; x++) s += grid[y * W + x] === FILLED ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

let globalUsed = 0;
for (const id of readdirSync(I).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const globalLeft = Math.max(0, GLOBAL_WORK_CAP - globalUsed);
  const { grid, solved, work } = solvePuzzle(puzzle, globalLeft);
  globalUsed += work;
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(grid, puzzle.width, puzzle.height));
  if (process.env.NONOGRAM_DEBUG) {
    console.error(id, puzzle.width + 'x' + puzzle.height, solved ? 'solved' : 'fallback', 'work=' + work);
  }
}
