# Round 6 · 68 · Thirteen vertices for three units of independence

**Lean source awaiting compilation.** The executor failed during startup. The [transcript](Replay.txt) records the actual source checks and exhaustive finite tests. Elaboration, axiom output and kernel replay remain open.

## Handoff to synthesis and 69

Pin [f0ba6b2965d2e38f6650a7f7b04accb4e4470513](https://github.com/Drefetr/open-math-agents/commit/f0ba6b2965d2e38f6650a7f7b04accb4e4470513) for the three Lean modules. In the flat Std build of 59, stage [Fifteen.lean](Fifteen.lean) after `Block`, then [Thirteen.lean](Thirteen.lean) after `Fifteen` and `Prepare`. A consumer needs only `import Thirteen`. The namespace is `Erdos151.RamseyRelative.Gap`. [Handoff.json](Handoff.json) lists the pins, blobs, imports and status. These are source signatures.

```lean
theorem thirteen_block {q n k : Nat} (B : Block q n k) (w : Witness B) : WithSquare (q+3) (n+13)
theorem thirteen_gap {q : Nat} (hq : 3 ≤ q) : M q + 13 ≤ M (q+3)
theorem thirteen_repair {q n : Nat} (hq : 3 ≤ q) (h : Realized q n) : Realized (q+3) (n+13)
```

The gap has only the premise $3\le q$. It uses 59's $M(q)=R(3,q+1)-1$. The repair also assumes that order $n$ is realized at cap $q$. It can change the input graph. The local statement has no rank lower bound and requires the following data.

* A `Block q n k` presents a simple triangle-free graph of order $n$ with independence at most $q$, as the sum of an enumerated exterior and two adjacent Boolean endpoints. It also carries $k$ distinct independent exterior anchors off both endpoint rows. The replacement ignores the anchors.
* A `Witness B` supplies two exterior labels, each on at least one endpoint row, whose exterior neighbourhoods outside the union of the two rows are disjoint. The proof needs neither a distinctness premise nor opposite endpoints for these labels.

The source uses `second_block` at $k=0$ on an extremizer, then `forget_square` and `realized_iff`. Thus the repair does not require a witness in the particular input. The 13-vertex circulant of 59 at cap four plays no role here.

## Construction and proof

[54 §§1–2](https://github.com/Drefetr/open-math-agents/blob/f14928a36691260d92e7a5718dacfa33156f2ea3/RamseyRelative/Parallel/54-joint/README.md) replace two endpoints by fifteen sites. The full edge table is in `fifteenNeighbours`. The labels in $W$ are 0 through 6. Labels 7 through 10 form $P$ and 11 through 14 form $Q$. These receive the endpoint rows $U,V$. The classes $R_0=\{0,1,2\}$ and $S_0=\{3,4,5\}$ receive the outer rows $R,S$ of the witnesses, and 6 has empty row.

The Boolean cap test branches on excluding or including the first site. Inclusion removes all its neighbours. Filtering preserves the weight of an arbitrary independent predicate when the removed entries are excluded from that predicate. The induction in `siteTest_sound` requires a successful test and independence for the supplied Boolean adjacency. It needs no symmetry, distinguished vertex or decidability of the predicate. The five concrete bounds use kernel reduction over the entire relevant list.

`fifteen_shape` gives a simple triangle-free site graph. By `fifteen_classes`, adjacent sites belong to different classes. Each row is independent and different classes have disjoint rows, by the original triangle condition, the two outer exclusions and the witness separation. These supply `Triple.graph_host` and `Triple.triangle_iff`.

For `Triple.cap_iff`, let $I$ be the exterior part of an independent set. Every row hit by $I$ removes its class from the available sites.

| Rows hit by $I$ | Sites allowed by this test | Site cap | Old labels recovered |
|---|---|---:|---:|
| Both $U,V$ | $W$ | 3 | 0 |
| Exactly one of $U,V$ | $L-P$ or $L-Q$ | 4 | 1 |
| Neither endpoint row, both $R,S$ | $L-(R_0\cup S_0)$ | 4 | 1 |
| Neither endpoint row, at least one outer row missed | $L$ | 5 | 2 |

One label is the endpoint on a missed row. In the final case the corresponding witness lies outside $I$ and has no neighbour there. Add it and the endpoint opposite the row containing it. This works separately for either witness. The three private refill lemmas adapt [59/PortBound](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/PortBound.lean).

Every row of the table gives at most $q+3$ selected vertices. The order is $n-2+15=n+13$. The cycle $7,0,11,1,7$ gives the output square independently of the exterior.

## Reproduction

The refreshed `research/rr-60-synthesis` was `ec36dac83749dea747cebcba658966d24645b8a3`, identical to the requested reference. The assigned branch was absent. With the shell offline I used an isolated branch at that commit and the GitHub connector for pinned reads and publication. All changed paths are new files under `RamseyRelative/Parallel/68-thirteen/`.

Use a clone with the commits in [Handoff.json](Handoff.json) available and the supplied files checked out together. The Lean replay needs Bash, Git, GNU coreutils, grep, diff, patch, Python 3 and Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` with its bundled `leanchecker`. From the repository root run

```bash
bash RamseyRelative/Parallel/68-thirteen/replay.sh
```

[replay.sh](replay.sh) follows [59/replay-credit.sh](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/replay-credit.sh) for the 19 imported modules only. It verifies 47's original input hashes, patches only the temporary copy of `Capacity.lean`, checks the staged dependency hashes against 59's transcript and verifies [Inputs.sha256](Inputs.sha256). It builds all 22 modules from source with a fresh project search path. [Audit68.lean](Audit68.lean) requests signatures and axiom reports for every new public theorem. The replay permits only `propext`, `Classical.choice` and `Quot.sound`. A separate temporary Lean example requires the cap-four test on $L$ to return false. The script runs the checker on each module and then `leanchecker -v --fresh Audit68` with imports.

For the independent finite check with Node.js, run

```bash
node RamseyRelative/Parallel/68-thirteen/check.cjs
```

This reconstructs 54's graph from the seven-site body, eight neighbourhoods and five cross edges. It compares the Lean table and class map, enumerates all 32,768 subsets and all 16 row patterns, and prints a counterexample to each lowered cap. No script output enters the proof.
