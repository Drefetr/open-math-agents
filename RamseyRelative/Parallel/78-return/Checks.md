# Provenance and verification

The source `research/rr-77-synthesis` was exactly `2769369847204c86047042aa5c5c99864268f210`, tree `74de6b7f5a1b0aa5eb8c25ea9841e05582e2ac91`. No later source changes were present on recheck. The destination `research/rr-78-return` was absent on inspection. The isolated sparse checkout used that commit with a read-only local object store and the GitHub connector for remote operations. Only `RamseyRelative/Parallel/78-return/` is added.

## Inputs read

Directories are relative to `RamseyRelative/Parallel/` unless stated otherwise. Earlier branches were read by immutable commit.

| Directory | Files | Pin |
|---|---|---|
| 77-synthesis | README.md, Bridge.md, Cut77.lean, Checks.md | source above |
| 60-synthesis | Bridge.md §1 | source above |
| Repository root, Cap18Research/Lean134/sources | Baseline.lean, WitnessProject.lean | source above |
| 37-descent | README.md, Incidence.md | `79be93ee8aaaa694c942c6a3cce9547424869259` |
| 59-gap | Credit.md | `1ad943d7bbf570823dad75738c089bb58ca2e0e5` |
| 61-critical | Double.md, Rank.md | `65c7c0d59dff685cf7f57bc167385a6d3b358608` |
| 63-cuts | Cuts.md | `d14140d844702593c9aad92b248ca8e4cbdc2b38` |
| 64-thick | Degrees.md, Pair.md, README.md | `3d6e18b84202267b304026bfaca1abf3fc0c70d7` |

The witness excess uses the existing `Erdos151.Cap18.project_intrinsic16` statement. This build does not rebuild that development, the prior Ramsey constructions or their numerical endpoints. [77's checks](../77-synthesis/Checks.md) describe the earlier verification scope.

## Lean results

All declarations are in `Erdos151.Return78`. The first three modules use the standard Lean environment only. The others use mathlib. The development uses a local symmetric irreflexive graph with vertex predicates.

| File | Checked implication |
|---|---|
| [Return.lean](Return.lean) | `returns_iff_hits` and `returns_iff_pairTests` identify every feasible exterior deletion for safe $D$. |
| [Ordered.lean](Ordered.lean) | `ordered_nodup`, `ordered_safe`, `ordered_extend` and `ordered_returns` for a list avoiding earlier rows. |
| [Pair.lean](Pair.lean) | `Row.common`, `pair_returns` and `pair_returns_of_off` include the case of rows containing both endpoints and covering all tips. |
| [PairCount.lean](PairCount.lean) | `pair_one_way`, `pair_neither` and `pair_mutual` give the three overlap deductions under the displayed order bound. |
| [Local.lean](Local.lean) | `quiet_rows`, `expensive_near` and `expensive_at` combine the pair implications with a local rigidity input. |
| [Pack.lean](Pack.lean) | `ordered_packing` proves the first inequality of (8) for any longest list on a finite set with the stated clique bound. |

For later integration use `expensive_near` with `limit = M C - M (C-2)`. Its `PairOrder` premise requires that returning $\{x,y\}$ for a thick edge off $U_x\cup U_y$ implies `limit < (U x ∪ U y).card`. This follows from the intrinsic order comparison. `Rigid` excludes a bipartite union of components in each link of thick edges. The side condition forbids two weak sides of a triangle on the given edge. `expensive_at` instead takes a retained thick neighbour. The derivation of the hypotheses from a minimum-marked failure, Theorem A, the Ramsey estimates and the classification of $T_4$ are paper proofs.

## Replay

Use native Lean 4.33.1 release `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` with `leanchecker` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474` with its packages and compiled imports. From the repository root set `math` to that mathlib checkout, then run

~~~bash
d="$PWD/RamseyRelative/Parallel/78-return"
python3 -B "$d/check.py"
(cd "$math" && lake env bash "$d/replay.sh")
~~~

With compiler and checker on `PATH` and absolute mathlib and package build paths on `LEAN_PATH`, run `bash "$d/replay.sh"` directly. This was the tested invocation. It builds the six modules in a fresh temporary directory and replays each with `leanchecker -v`. All six passed. The 16 printed theorem audits use only subsets of `propext`, `Classical.choice` and `Quot.sound`. No fresh replay of the entire mathlib import closure is claimed.

The Python 3.12.16 check uses only the standard library. On every labelled simple graph of orders one through five it enumerates each nonempty safe $D$ and every $X$ outside it. It evaluates the return directly by testing all subsets in the induced graph, independently of the triple conditions. For each $D$ it separately minimises (3) by splitting link edges and enumerating residual covers. It also checks twelve tripartite minima by direct enumeration against the analytic formula in [Returns §1](Returns.md). These controls are not premises of any exclusion.

~~~text
Graphs, nonempty safe sets, erasure tests 1099 18258 166767
K(3,t,t) with t = 3 passed four direct minima
K(3,t,t) with t = 4 passed four direct minima
K(3,t,t) with t = 5 passed four direct minima
~~~

To check the single-commit publication from a clone with both objects available run

~~~bash
base=2769369847204c86047042aa5c5c99864268f210
git fetch --no-tags origin refs/heads/research/rr-78-return
tip=$(git rev-parse FETCH_HEAD)
test "$(git show -s --format=%P "$tip")" = "$base"
git diff --check "$base" "$tip"
git diff --name-status "$base" "$tip"
~~~

The complete diff should consist of twelve additions here, the six Lean files, four Markdown files and two replay programs.
