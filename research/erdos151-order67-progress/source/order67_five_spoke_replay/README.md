# Five-spoke grade-eleven replay

These checks treat order 67 with fourteen high vertices, ordinary independence twelve or thirteen, maximum bare degree eleven, and a marked $p=(11,5)$. The written proof supplies the terminal reductions and the exclusion of grade-eleven vertices with fewer than five low bare neighbors.

Run from the repository root. The full replay uses Node.js 22.17.0, Python 3.13.4 and Rust 1.98.1 with the `wasm32-wasip1` target. The Rust driver selects the toolchain with `rustc +1.98.1`. The Python verifier uses only the standard library.

```text
node order67_five_spoke_replay/replay.js
```

Pass a scope from the table as the first argument to run it separately. The driver asserts the census totals and writes them to standard output. The `old-v-eleven` and `root-no-x` scopes use Rust, `old-v-twelve` uses Python, and `root-low-two` and `root-six-spoke` use both.

| Scope | Necessary-condition replay |
| --- | --- |
| `old-y` | Excludes an old $Y=(11,7)$ with 18,146 bare graph completions and minimum weighted low incidence 335. |
| `old-x` | Excludes an old $X=(10,8)$ across its eight possible chosen-$W$ profiles, using the old-$Y$ exclusion. The smallest weighted low incidence is 267. |
| `old-c` | In the branch where $X,Y$ are absent globally, excludes an old $C=(11,6)$ across 1,903 completions with zero optimistic survivors. |
| `old-v-thirteen` | Under the same exclusions and with no old $C$, examines 20 bare high graphs for an old $V=(9,8)$ terminal of order thirteen. All fail the optimistic probes. |
| `old-v-eleven` | Examines 90 profiles, 7,362 cuts and 9,919,106 completions for an old $V$ terminal of order eleven. All fail the optimistic probes. |
| `old-v-twelve` | Treats the three possible twelve-vertex supports of an old $V$. The seven-high scope retains 27 exact high labels and verifies an integer low-incidence contradiction for each. |
| `root-no-x` | Checks the local eleven and three one-step enlargements at the five-spoke mark, including the local eleven with four eight-spoke highs and the forced old-$A=(10,7)$ subcase. All 5,352,237 completions sent to the optimistic probes fail. |
| `root-low-two` | Checks the remaining twelve formed by replacing one low spoke with two highs. It examines 36,119,419 completions and verifies the contradiction for each of the 29 projections that survive the initial screens. |
| `root-six-spoke` | Treats a marked $C=(11,6)$ with $X$ absent globally after the five-spoke exclusion. It rejects all 3,765,485 twelve-terminal graphs and checks the nine remaining thirteen-terminal projections for forced low excess. |

The shared checker enumerates bare-independent high supports, applies the local terminal bounds and tests all compatible high labels. The old-$X$ and old-$C$ checks share the crossing-matrix enumeration with their respective budgets. The analytic argument reduces each scope to the profiles listed in its source.

The order-eleven driver writes each binary projection stream to a temporary directory, checks its SHA-256 digest, then runs the compiled screen. To rerun one partition, pass `0-2`, `3-29`, `30-59` or `60-89` to `node order67_five_spoke_replay/old_v_eleven.js`.

The order-twelve driver regenerates the 27 labeled high graphs and compares each record to its certificate. The verifier reconstructs the necessary low-incidence inequalities and checks the saved positive integer weights. To select one terminal mode or a specific Python executable, use, for example, `node order67_five_spoke_replay/old_v_twelve.js keep-seven --python python`.

The root driver also checks the hash of each generated projection stream. Pass `eleven-no-a`, `eleven-four-eight-spoke`, `eleven-with-a-forced`, `append`, `swap-high`, or `swap-low-one` to `node order67_five_spoke_replay/root_no_x.js` to run a single root scope.

The final two-high swap writes a 1.66 GB binary projection stream to the system temporary directory, checks its hash, and regenerates the 29 typed projections for the Python refinement. Its verifier checks the individual terminal, compatibility and incidence conditions using the standard library.

Pass `twelve` or `thirteen` to `node order67_five_spoke_replay/root_six_spoke.js` to run one six-spoke scope. The thirteen verifier recomputes the auxiliary terminal options and checks that each forces bare excess beyond the root's budget.
