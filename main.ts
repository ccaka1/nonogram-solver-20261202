// Nonogram solver for make.fun's "Build the best nonogram solver, 2 December 2026".
// One program answers all 10 instances of a set in a single run, within one wall
// budget, deterministically: budgets are counted in work (line solves and search
// nodes), never read from the clock, so two executions write the same bytes.
//
// Method: exact line solving by dynamic programming (every placement of a line's
// blocks consistent with the cells known so far is weighed, and only the cells
// every placement agrees on are set), iterated to a fixed point over rows and
// columns; when that stalls, full single-cell probing (each unknown cell tried
// both ways; a value that contradicts is ruled out, cells both trials agree on
// are set); when that stalls too, depth-first search branching on the whole
// placements of the unsolved line with the fewest consistent placements, which
// settles dozens of cells per branch. A line with too many placements falls back
// to branching on its first unknown cell. Node 22 runs this file as it is
// (erasable TypeScript only: plain JavaScript plus imports). Standard library
// only; no network, no clock, no randomness.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Work budgets, counted in line solves. Deterministic: the same puzzles always
// take the same path, so the two graded executions agree. The per-puzzle cap is
// a fair share of what is left when the puzzle starts, so one hard puzzle can
// never starve the ones after it.
const TOTAL_WORK = 800000;
const NODES_PER_PUZZLE = 300000;
const MAX_PLACEMENTS = 64;

let work = 0;
let workLimit = TOTAL_WORK;
let overBudget = false;

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

// Scratch space for one line solve, sized for the longest line of the puzzle.
function makeScratch(maxLen, maxBlocks) {
  const W = maxLen + 2;
  return {
    fwd: new Uint8Array((maxBlocks + 1) * (maxLen + 1)),
    bwd: new Uint8Array((maxBlocks + 1) * W),
    canEmpty: new Uint8Array(maxLen),
    fillMark: new Int32Array(maxLen + 1),
    prefFilled: new Int32Array(maxLen + 1),
    prefEmpty: new Int32Array(maxLen + 1),
    cnt: new Float64Array((maxBlocks + 1) * (maxLen + 1)),
    W1: maxLen + 1,
    W2: W,
  };
}

// Solve one line exactly: `line` (length L, cells UNKNOWN/FILLED/EMPTY) against
// `clue` (block lengths). Writes the cells every consistent placement agrees on
// into `out` and returns true, or returns false when no placement fits.
function solveLine(line, clue, out, s) {
  const L = line.length;
  const k = clue.length;
  const { fwd, bwd, canEmpty, fillMark, prefFilled, prefEmpty, W1, W2 } = s;
  // The scratch is reused across calls, so every cell the loops below read
  // must be written here first: the prefix sums start at 0, no block fits
  // in an empty prefix, and no block fits in an empty suffix.
  prefFilled[0] = 0;
  prefEmpty[0] = 0;
  for (let i = 0; i < L; i++) {
    prefFilled[i + 1] = prefFilled[i] + (line[i] === FILLED ? 1 : 0);
    prefEmpty[i + 1] = prefEmpty[i] + (line[i] === EMPTY ? 1 : 0);
  }
  // fwd[j * W1 + i]: blocks 0..j-1 fit in [0, i).
  for (let i = 0; i <= L; i++) fwd[i] = prefFilled[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) fwd[j * W1] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
      if (!ok) {
        const st = i - len;
        if (st >= 0 && prefEmpty[i] - prefEmpty[st] === 0) {
          if (j === 1) ok = fwd[st] === 1;
          else ok = st >= 1 && line[st - 1] !== FILLED && fwd[prev + st - 1] === 1;
        }
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;
  // bwd[j * W2 + i]: blocks j..k-1 fit in [i, L).
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = prefFilled[L] - prefFilled[i] === 0 ? 1 : 0;
  for (let j = 0; j < k; j++) bwd[j * W2 + L] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
      if (!ok) {
        const e = i + len;
        if (e <= L && prefEmpty[e] - prefEmpty[i] === 0) {
          if (j === k - 1) ok = bwd[k * W2 + e] === 1;
          else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
        }
      }
      bwd[base + i] = ok ? 1 : 0;
    }
  }
  // A cell can be empty when some split of the blocks leaves it out.
  for (let c = 0; c < L; c++) {
    canEmpty[c] = 0;
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  // A cell can be filled when some block's placement covers it.
  fillMark.fill(0, 0, L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let st = 0; st + len <= L; st++) {
      if (prefEmpty[st + len] - prefEmpty[st] !== 0) continue;
      const left = j === 0 ? fwd[st] === 1 : st >= 1 && line[st - 1] !== FILLED && fwd[j * W1 + st - 1] === 1;
      if (!left) continue;
      const e = st + len;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fillMark[st]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    const f = run > 0;
    const e = canEmpty[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

// How many placements of `clue` fit `line`, capped at cap + 1. Same recurrence
// as solveLine's forward table, but counting instead of deciding.
function countPlacements(line, clue, s, cap) {
  const L = line.length;
  const k = clue.length;
  const { cnt, prefFilled, prefEmpty, W1 } = s;
  prefFilled[0] = 0;
  prefEmpty[0] = 0;
  for (let i = 0; i < L; i++) {
    prefFilled[i + 1] = prefFilled[i] + (line[i] === FILLED ? 1 : 0);
    prefEmpty[i + 1] = prefEmpty[i] + (line[i] === EMPTY ? 1 : 0);
  }
  for (let j = 1; j <= k; j++) cnt[j * W1] = 0;
  const add = (a, b) => {
    const v = a + b;
    return v > cap ? cap + 1 : v;
  };
  for (let i = 0; i <= L; i++) cnt[i] = prefFilled[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let v = line[i - 1] !== FILLED ? cnt[base + i - 1] : 0;
      const st = i - len;
      if (st >= 0 && prefEmpty[i] - prefEmpty[st] === 0) {
        if (j === 1) v = add(v, cnt[st]);
        else if (st >= 1 && line[st - 1] !== FILLED) v = add(v, cnt[prev + st - 1]);
      }
      cnt[base + i] = v;
    }
  }
  return cnt[k * W1 + L];
}

// Every placement of `clue` that fits `line`, as full line values (FILLED /
// EMPTY), at most `cap` of them. Depth-first over the blocks, pruned by the
// forward/backward feasibility of solveLine's tables (recomputed here).
function enumPlacements(line, clue, s, cap) {
  const L = line.length;
  const k = clue.length;
  const { fwd, bwd, prefFilled, prefEmpty, W1, W2 } = s;
  prefFilled[0] = 0;
  prefEmpty[0] = 0;
  for (let i = 0; i < L; i++) {
    prefFilled[i + 1] = prefFilled[i] + (line[i] === FILLED ? 1 : 0);
    prefEmpty[i + 1] = prefEmpty[i] + (line[i] === EMPTY ? 1 : 0);
  }
  for (let i = 0; i <= L; i++) fwd[i] = prefFilled[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) fwd[j * W1] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
      if (!ok) {
        const st = i - len;
        if (st >= 0 && prefEmpty[i] - prefEmpty[st] === 0) {
          if (j === 1) ok = fwd[st] === 1;
          else ok = st >= 1 && line[st - 1] !== FILLED && fwd[prev + st - 1] === 1;
        }
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = prefFilled[L] - prefFilled[i] === 0 ? 1 : 0;
  for (let j = 0; j < k; j++) bwd[j * W2 + L] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
      if (!ok) {
        const e = i + len;
        if (e <= L && prefEmpty[e] - prefEmpty[i] === 0) {
          if (j === k - 1) ok = bwd[k * W2 + e] === 1;
          else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
        }
      }
      bwd[base + i] = ok ? 1 : 0;
    }
  }
  const out = [];
  const cur = new Int8Array(L).fill(EMPTY);
  const place = (j, from) => {
    if (out.length >= cap) return;
    if (j > 0 && line[from - 1] === FILLED) return;
    if (j === k) {
      // No filled cell may sit after the last block. (from can pass L when
      // the last block ends exactly at the line's end: nothing is left.)
      if (from <= L && prefFilled[L] - prefFilled[from] !== 0) return;
      out.push(cur.slice());
      return;
    }
    const len = clue[j];
    for (let st = from; st + len <= L; st++) {
      if (line[st] === EMPTY) continue;
      if (prefEmpty[st + len] - prefEmpty[st] !== 0) continue;
      // The gap before this block must hold no filled cell.
      if (prefFilled[st] - prefFilled[from] !== 0) continue;
      if (j > 0 && line[st - 1] === FILLED) continue;
      const e = st + len;
      // The rest must still be placeable after this block.
      const restOk = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!restOk) continue;
      for (let c = st; c < e; c++) cur[c] = FILLED;
      place(j + 1, e + 1);
      for (let c = st; c < e; c++) cur[c] = EMPTY;
      if (out.length >= cap) return;
      if (line[st] === FILLED) break; // a filled cell must be covered: no later start.
    }
  };
  place(0, 0);
  return out;
}

// Line solving to a fixed point on `grid` (changed in place). Returns
// 'solved', 'stuck' or 'contradiction'. Dirty flags say which lines to solve.
function propagate(puzzle, grid, ctx, rowDirty, colDirty) {
  const { width: W, height: H, rows, cols } = puzzle;
  const { scratch, rowBuf, rowOut, colBuf, colOut } = ctx;
  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work > workLimit || work > TOTAL_WORK) {
        overBudget = true;
        return 'stuck';
      }
      if (!solveLine(rowBuf, rows[y], rowOut, scratch)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work > workLimit || work > TOTAL_WORK) {
        overBudget = true;
        return 'stuck';
      }
      if (!solveLine(colBuf, cols[x], colOut, scratch)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verify(puzzle, grid) ? 'solved' : 'contradiction';
}

function lineClue(cells) {
  const out = [];
  let n = 0;
  for (const c of cells) {
    if (c === FILLED) n++;
    else if (n > 0) {
      out.push(n);
      n = 0;
    }
  }
  if (n > 0) out.push(n);
  return out;
}

function verify(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    const col = [];
    for (let y = 0; y < H; y++) col.push(grid[y * W + x]);
    if (!same(lineClue(col), cols[x])) return false;
  }
  return true;
}

// Propagate a trial value on a copy; returns the copy and its status.
function trial(puzzle, grid, cell, value, ctx) {
  const g = grid.slice();
  g[cell] = value;
  const { width: W, height: H } = puzzle;
  const dr = new Uint8Array(H);
  const dc = new Uint8Array(W);
  dr[(cell / W) | 0] = 1;
  dc[cell % W] = 1;
  const status = propagate(puzzle, g, ctx, dr, dc);
  return { grid: g, status };
}

// Full single-cell probing on `grid` (changed in place): line solving, then
// each unknown cell tried filled and empty; a value that contradicts is ruled
// out, the cells both trials agree on are set. Returns 'solved', 'stuck',
// 'contradiction', or 'moved'.
function probe(puzzle, grid, ctx) {
  const { width: W, height: H } = puzzle;
  const r0 = propagate(puzzle, grid, ctx, new Uint8Array(H).fill(1), new Uint8Array(W).fill(1));
  if (r0 !== 'stuck' || overBudget) return r0;
  let moved = false;
  for (let cell = 0; cell < grid.length; cell++) {
    if (grid[cell] !== UNKNOWN) continue;
    const a = trial(puzzle, grid, cell, FILLED, ctx);
    if (overBudget) return 'stuck';
    if (a.status === 'solved') {
      grid.set(a.grid);
      return 'solved';
    }
    const b = trial(puzzle, grid, cell, EMPTY, ctx);
    if (overBudget) return 'stuck';
    if (b.status === 'solved' && a.status === 'contradiction') {
      grid.set(b.grid);
      return 'solved';
    }
    if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
    if (a.status === 'contradiction') {
      grid.set(b.grid);
      moved = true;
    } else if (b.status === 'contradiction') {
      grid.set(a.grid);
      moved = true;
    } else {
      let changed = false;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
          grid[i] = a.grid[i];
          changed = true;
        }
      }
      if (changed) moved = true;
    }
  }
  return moved ? 'moved' : 'stuck';
}

// Settle a grid: propagate, probe while it moves, and report the outcome.
function settle(puzzle, grid, ctx) {
  const { width: W, height: H } = puzzle;
  for (;;) {
    const p = probe(puzzle, grid, ctx);
    if (p !== 'moved' || overBudget) return p;
  }
}

// The unsolved line with the fewest consistent placements, and its placements
// when there are few enough to branch on. Null when the grid is full.
function pickBranchLine(puzzle, grid, ctx) {
  const { width: W, height: H, rows, cols } = puzzle;
  const { scratch, rowBuf, colBuf } = ctx;
  let best = null;
  let bestCount = Infinity;
  const consider = (isRow, index, line, clue) => {
    let unknown = 0;
    for (let i = 0; i < line.length; i++) if (line[i] === UNKNOWN) unknown++;
    if (unknown === 0) return false;
    const n = countPlacements(line, clue, scratch, MAX_PLACEMENTS);
    if (n < bestCount) {
      bestCount = n;
      best = { isRow, index, count: n };
      return n <= 2;
    }
    return false;
  };
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) rowBuf[x] = grid[y * W + x];
    if (consider(true, y, rowBuf, rows[y])) break;
  }
  if (!best || bestCount > 2) {
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) colBuf[y] = grid[y * W + x];
      if (consider(false, x, colBuf, cols[x])) break;
    }
  }
  if (!best) return null;
  let line;
  let clue;
  if (best.isRow) {
    line = new Int8Array(W);
    for (let x = 0; x < W; x++) line[x] = grid[best.index * W + x];
    clue = rows[best.index];
  } else {
    line = new Int8Array(H);
    for (let y = 0; y < H; y++) line[y] = grid[y * W + best.index];
    clue = cols[best.index];
  }
  const placements = best.count <= MAX_PLACEMENTS ? enumPlacements(line, clue, scratch, MAX_PLACEMENTS) : null;
  return { ...best, line, clue, placements };
}

// Depth-first search for one solution.
function search(puzzle, grid, ctx, nodes) {
  if (nodes.count <= 0 || overBudget) return null;
  nodes.count--;
  const status = settle(puzzle, grid, ctx);
  if (status === 'solved') return grid;
  if (status !== 'stuck' || overBudget) return null;
  if (nodes.count <= 0) return null;
  const branch = pickBranchLine(puzzle, grid, ctx);
  if (!branch) return null;
  const { width: W, height: H } = puzzle;
  if (branch.placements && branch.placements.length > 0) {
    for (const p of branch.placements) {
      const g = grid.slice();
      if (branch.isRow) {
        for (let x = 0; x < W; x++) g[branch.index * W + x] = p[x];
      } else {
        for (let y = 0; y < H; y++) g[y * W + branch.index] = p[y];
      }
      const found = search(puzzle, g, ctx, nodes);
      if (found) return found;
      if (nodes.count <= 0 || overBudget) return null;
    }
    return null;
  }
  // Too many placements to enumerate: branch on the line's first unknown cell.
  let cell = -1;
  if (branch.isRow) {
    for (let x = 0; x < W; x++) {
      if (grid[branch.index * W + x] === UNKNOWN) {
        cell = branch.index * W + x;
        break;
      }
    }
  } else {
    for (let y = 0; y < H; y++) {
      if (grid[y * W + branch.index] === UNKNOWN) {
        cell = y * W + branch.index;
        break;
      }
    }
  }
  if (cell < 0) return null;
  for (const v of [FILLED, EMPTY]) {
    const g = grid.slice();
    g[cell] = v;
    const found = search(puzzle, g, ctx, nodes);
    if (found) return found;
    if (nodes.count <= 0 || overBudget) return null;
  }
  return null;
}

function solvePuzzle(puzzle, cap) {
  const { width: W, height: H } = puzzle;
  const maxLen = Math.max(W, H);
  let maxBlocks = 0;
  for (const c of [...puzzle.rows, ...puzzle.cols]) if (c.length > maxBlocks) maxBlocks = c.length;
  const ctx = {
    scratch: makeScratch(maxLen, maxBlocks),
    rowBuf: new Int8Array(W),
    rowOut: new Int8Array(W),
    colBuf: new Int8Array(H),
    colOut: new Int8Array(H),
  };
  workLimit = work + cap;
  overBudget = false;
  const grid = new Int8Array(W * H);
  const nodes = { count: NODES_PER_PUZZLE };
  const found = search(puzzle, grid, ctx, nodes);
  return found ?? grid;
}

function gridText(puzzle, grid) {
  const { width: W, height: H } = puzzle;
  const rows = [];
  for (let y = 0; y < H; y++) {
    let s = '';
    for (let x = 0; x < W; x++) s += grid[y * W + x] === FILLED ? '#' : '.';
    rows.push(s);
  }
  return rows.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
for (let n = 0; n < ids.length; n++) {
  const id = ids[n];
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  // Fair share of the work left, so a hard puzzle never starves the rest.
  const left = TOTAL_WORK - work;
  const cap = Math.max(1000, Math.floor(left / (ids.length - n)));
  const grid = solvePuzzle(puzzle, cap);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
