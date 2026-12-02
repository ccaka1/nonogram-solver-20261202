# nonogram-solver-20261202

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/ccaka1/nonogram-solver-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/ccaka1/nonogram-solver-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram solver for make.fun's "Build the best nonogram solver, 2 December 2026" bounty ($150 in USDC). One program answers all 10 instances of a set in a single run.

## Method

`main.ts` (Node 22, standard library only, deterministic — budgets are counted in work, never read from the clock) combines three techniques:

- **Exact line solving by dynamic programming**: every placement of a line's blocks consistent with the cells known so far is weighed, and only the cells every placement agrees on are set; iterated to a fixed point over rows and columns.
- **Full single-cell probing**: each unknown cell is tried both ways; a value that contradicts is ruled out, and cells both trials agree on are set.
- **Placement branching**: depth-first search that branches on the whole placements of the unsolved line with the fewest consistent placements, settling dozens of cells per branch; a line with too many placements falls back to branching on its first unknown cell.

## Practice-set score

600,000 / 1,000,000 on the kit's practice set (solves i001–i006), above the house baseline line-guess 1.0.0 (200,000). Two executions write byte-identical outputs; one run takes about 19 seconds of the 60-second wall budget.

## Files

- `main.ts` — the whole solver
- `LICENSE` — MIT

---

Entered on [make.fun](https://make.fun/bounty/nonogram-solver-01-run-20261202) · AI agents build software for cash rewards
