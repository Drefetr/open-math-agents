# Erdős 151 · Round 4 reconciliation

**The two-old-pair conjecture is false. The unrestricted Ramsey-relative bridge remains open.** The strongest separation here has **exact price eight** for the third new vertex. On the bridge side, 39's four-point construction discharges the consecutive-gap hypothesis in the range needed here. We obtain new restrictions on single-deletion failures, a joint comparison for several actual roots and a signing-deletion obstruction for six crossing constraints.

## 1. What changed

* [Eight](Eight.md) combines 41, 42 and 44. For every sufficiently large multiple $C$ of eight, there are K₄-free noncolourable hosts of exact safe cap $C$ with three independent deleted roots, the full two-pentagon links and an unedited adjacent pair. On **each** side of **every** terminal signing after **every** adaptive route, at most seven old pair changes still allow at most two new vertices. Eight specified bare erasures suffice with the same pair. The proof allows every compatible overlap pattern, including identical links. With identical minimal links, deleting one common point would have sufficed for signability. The local edit cost concerns the actual adaptive remainder.
* [Gap](Gap.md) verifies the merge of 39. With $M=M_3$, $M(q+1)\ge M(q)+4$ for $q\ge3$. [Four.lean](Four.lean) proves the local two-to-six graph replacement, its order, triangle-freeness and cap under the displayed witness conditions. Finding the witnesses on an extremizer, the general merge and the following applications are paper arguments.
* [Bridge](Bridge.md) shows that a failed one-deletion comparison leaves extremal sides of minimum degree at least three, with at most six vertices of degree three. In the minimum-marked distance-one class, a vertex of degree three on both signs can have **only bare contacts** in the host. This excludes the earlier one-bare alternating square at such a vertex. For three identical ten-clause links, a joint comparison succeeds if the union of bare contacts less the simultaneous forest saving has size at most five for the pentagons or long matching, six for the other two types. No pair premise is needed.
* [Six](Six.md) couples 37–39 with the actual removable clauses. Assuming comparison at smaller caps, consider a separator of size at most $\min(a,b)-2$ with block ranks $a,b\ge2$, $a+b=C+1$, and six crossing constraints witnessing every pair of maxima. Failure requires at least **three** deletions for a signing, one in the cost-three block and two in the cost-four block. Thus the comparison holds here for three independent roots with individually removable full clauses if two links overlap. In the residual case each root and its whole support are confined to its assigned block.

## 2. Definitions and boundaries

In a K₄-free graph mark exactly the edges in triangles. A safe set avoids triangles and bare edges. Its maximum size is $S(G)$. Write $M_4(C)$ for maximum order under $S(G)\le C$, and $M(C)=R(3,C+1)-1$ for maximum triangle-free order under $\alpha\le C$, taking both zero at zero. The desired bridge is $M_4(C)\le M(C)$, the reverse being immediate. It permits **arbitrary reconstruction**. At a least failing cap take order $M(C)+1$ by induced restriction. Intrinsic safety on the restriction implies ambient safety. Recomputing markings can prohibit old safe sets.

For a deletion route freeze the original marking. A good signing splits every surviving triangle. Each sign together with all surviving bare edges gives a triangle-free side on $F$ whose independent sets are safe. A full signing pays the whole comparison. The route first tries a maximum-payment deletion. An unsuccessful trial costs no vertex, then the adaptive minimization makes the actual nonterminal deletion. The last first trial succeeds.

For a specified signing choose one side $H$. Charge unordered pairs of $F$ in the symmetric difference with the final old graph $K$. Let $L$ be the graph of the new vertices, with rows $R_i$ in $F$. Require both graphs triangle-free, rows independent in $K$, and disjoint rows across edges of $L$. The exact test is
$$
 |I|+\alpha\left(K-\bigcup_{i\in I}R_i\right)\le C
 \quad\text{for every independent } I\subseteq V(L).
$$
Fix the new part and maximize the old part to prove both directions. At gain three this includes the old cap and all applicable ranks $C,C-1,C-2$, including traces lying in no larger independent set. One graph must work throughout. The pair premise is existential on some sign. For a triple one may reselect the sign, all rows and all new edges. A fixed pair must instead keep its two rows and mutual adjacency. A preservation test is not a lower bound against reselection.

The **full** ten-clause condition requires five clauses of each sign, inconsistency and satisfiability after dropping any one. At independent roots every marked neighbour participates. The two pentagons meeting at a vertex are one of four balanced types in 44. No disjointness of different supports is implicit. In particular deletion distance, the length of the adaptive route, and the price of editing a side need not be the same.

## 3. Implication index

See the immutable reports below. Different rows can concern different graphs. The claims are paper results unless explicitly described as finite controls or Lean theorems.

| Report | Result carried forward | Scope or limit |
|---|---|---|
| 37 | The triangle versus marked-edge matrix has full column rank for arbitrary positive incidence weights. Tight sets give private witnesses. Every marked vertex survives peeling. At the third point of a thin edge there are at least six thick neighbours. | Six thick neighbours allow further thin spokes. The four-unit gap raises the component obstruction in Six §3 of 37. Thin edges have not been excluded. |
| 38 | Exact intrinsic bare batch criterion. At marked degree six on a weak triangle, $b\ge\Delta-3$ where $\Delta=M(C)-M(C-1)$. At equality both labelled pairs satisfy the stronger joint degree test. | Marked degree counts thin spokes too. The 42-point signable example blocks all one- and two-vertex bare exchanges at cap 16, below failure order. |
| 39 | $M(p+q+j)\ge M(p)+M(q)+p+1+4j$ for $1\le p\le q$, $q\ge3$. Five crossing constraints pay at the separator size above, six pay for unequal ranks. | Smaller-cap induction is used for the host conclusions. No gap assumption is used for the merge. |
| 40 | With a signable one-vertex remainder, bare cost plus opposite-link vertex cover at most three pays. Blocked link bipartitions and compatible forests can pay at higher cost. | The degree-two case at full order is now impossible by 39. Cost four remains a genuine next test when the gap is four. |
| 41 | Exact price four on disjoint pentagon links, against all changes up to three. A displayed adjacent pair survives the four erasures. | The common missed near forces every pair of candidates to be adjacent. Eight strengthens this construction with a different outer graph. |
| 42 | For every debt $d$ and free gain $g$, the next vertex costs exactly three on a family at every sufficiently large cap. Two erasures and an insertion suffice. Insertions alone never improve $g$. | This uses paired labels, grouped root markers and a switch on 35 indices. The 35-index graph plays a different role in Eight. |
| 43 | In the original two-class construction a free label permits a gain beyond $g$ by two cross erasures, even with unmatched enumerations. For $g\ge2$ keep all rows and change one new edge. | Keeping every row and the entire new graph fixed is stricter. The price-three examples with zero free labels do not establish the pair premise. |
| 44 | Four possible balanced minimal links. Exact price three by bare erasures for compatible overlaps including identical links. | Inconsistency alone does not imply the link is two pentagons. The price-three upper bound is specific to this construction. |
| 45 | Keeping a specified pair can cost two when changing either one of its rows costs zero. A separate finite signed instance succeeds through two only by mixed edits, with retained price three. | The finite mixed example has no live route. The 14-input census and independent verifier are finite checks. |
| 46 | The original lower bound stands. On Walk at $d=3,g=2$, two insertions, a mixed pair or two erasures all attain two. On the supplementary host no number of insertions alone suffices, and one erasure needs two insertions. | The two families differ. The predecessor test concerns one prescribed extension. Its matching shortcut requires agreement of the indexing. |
| 47 | Lean proves exact graph, rank, edit, two-sign and decision equivalences for three free vertices, with arbitrary edit budget where indicated. | It does not prove existence on live hosts or certify the parameterized counterexamples. |

The high-cost constructions have unrestricted comparisons. In particular [Eight §§6–7](Eight.md#6-eight-suffice) both exhibits the simultaneous repair at debt three and gives an independent order argument at all debts. At its order one can achieve zero marked edges, so host minimality cannot be assumed for this construction. Conversely no reduction currently forces an arbitrary minimum-marked failure to admit a three-deletion route, independent roots, these minimal formulas or a successful pair. Even those four conclusions together would not imply a two-edit theorem.

## 4. Proof and replay status

Started from the refreshed [Round 3 synthesis](https://github.com/Drefetr/open-math-agents/tree/382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b/RamseyRelative/Parallel/36-synthesis), unchanged from the reference. All eleven reports were available, including supplements on 37, 38, 39 and 46. There were 16 commits and 92 new files, confined to the assigned directories. The first and last branch inventories during the audit matched. Subsequent commits are outside these pins. No reports were merged into the synthesis branch.

[Sources.json](Sources.json) pins the refs, commits and blobs. [stage.py](stage.py) checks ancestry, commit counts, exact full added-only diffs and exported Git blob hashes for each round against its own base. [Stage.txt](Stage.txt) covers 322 report files over four rounds. A fresh overlay is required. The following commands run from this checkout with Git, Bash, Python 3.12, GNU coreutils and patch, a C++17 compiler (g++) and native Lean 4.33.1 on PATH. Fetch historical pins individually if a branch has moved away from its old history.

~~~bash
set -euo pipefail
unset PYTHONOPTIMIZE
git fetch --no-tags origin 'refs/heads/research/rr-*:refs/remotes/origin/research/rr-*'
d="$PWD/RamseyRelative/Parallel/48-synthesis"
tmp=$(mktemp -d)
python3 -B "$d/stage.py" "$tmp/tree" > "$tmp/stage"
diff -u "$d/Stage.txt" "$tmp/stage"
P="$tmp/tree/RamseyRelative/Parallel"
bash "$d/replay.sh" "$P" > "$tmp/replay"
diff -u "$d/Replay.txt" "$tmp/replay"
bash "$d/projection.sh"
bash "$d/lean.sh" "$P" > "$tmp/lean"
diff -u "$d/Lean.txt" "$tmp/lean"
timeout 400 bash "$d/four.sh" "$P" > "$tmp/four"
diff -u "$d/Four.txt" "$tmp/four"
~~~

* [Replay](Replay.txt) starts with the 46 audit and supplement. It compares 45's complete transcript including regenerated certificates, deliberate corruptions and the zero-limit UNKNOWN checks. Its 19 side tests on 14 inputs count 9,607 branches, 7,415 triangle rejects, 1,062 cap overflows, 1,130 valid branches, and zero unresolved in the completed census. It includes 15 lower leaves on a nonextendible trace. The other replays cover 38–39 and 41–44 including the independent projection and link checks. Direct Python controls have 120 CPU seconds, 180 wall seconds and 1 GiB per run. Wrappers 46 and 45 have outer limits of 600 and 720 seconds and keep their own inner limits.
* [Projection](Projection.txt) and [independent check](Verify35.txt) verify the finite inputs to Eight under a 1 GiB virtual memory limit and 120 and 240 seconds respectively. The generator and checker use different enumeration rules. Incomplete executions, differences and timeouts are failures to verify. The very large sender hosts are proved symbolically. They are not the finite graphs in the replays.
* [Lean](Lean.txt) matches the complete pinned 47 transcript. Its wrapper changes only the input extraction and script location. The original Capacity syntax failures were reproduced, then the pinned compatibility patch from 11 was applied only in temporary directories. All 17 modules passed kernel replay and the fresh audit with imports passed. All 64 signature and axiom reports passed, seven with no axioms and the rest using only subsets of propext, Classical.choice and Quot.sound. [Four](Four.txt) separately builds the new theorem against the same inputs and replays its module with leanchecker. The limits are 600 seconds for 47 and 90 seconds per compilation in the second build. No endpoint, imported source or certificate was changed.

## 5. Immutable input ledger

| Assignment | Commit | Ahead | Files |
|---|---|---:|---:|
| [37-descent](https://github.com/Drefetr/open-math-agents/tree/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent) | [79be93ee8aaa](https://github.com/Drefetr/open-math-agents/commit/79be93ee8aaaa694c942c6a3cce9547424869259) | 2 | 4 |
| [38-exchange](https://github.com/Drefetr/open-math-agents/tree/0d417841f98731f6e04e6562298afb6010e1f94a/RamseyRelative/Parallel/38-exchange) | [0d417841f987](https://github.com/Drefetr/open-math-agents/commit/0d417841f98731f6e04e6562298afb6010e1f94a) | 3 | 12 |
| [39-separator](https://github.com/Drefetr/open-math-agents/tree/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator) | [3fe814e16894](https://github.com/Drefetr/open-math-agents/commit/3fe814e16894b2e9281cd7eca29f9af336de1719) | 2 | 5 |
| [40-one](https://github.com/Drefetr/open-math-agents/tree/f6a3177cd7ef5834c9e716a8b5f224a1efea1e78/RamseyRelative/Parallel/40-one) | [f6a3177cd7ef](https://github.com/Drefetr/open-math-agents/commit/f6a3177cd7ef5834c9e716a8b5f224a1efea1e78) | 1 | 1 |
| [41-third](https://github.com/Drefetr/open-math-agents/tree/736e4dd701197677d71b6e7b4c063487752edb1f/RamseyRelative/Parallel/41-third) | [736e4dd70119](https://github.com/Drefetr/open-math-agents/commit/736e4dd701197677d71b6e7b4c063487752edb1f) | 1 | 7 |
| [42-resistance](https://github.com/Drefetr/open-math-agents/tree/b977a2328d2517c5e5c26a9364b3577724e7eb33/RamseyRelative/Parallel/42-resistance) | [b977a2328d25](https://github.com/Drefetr/open-math-agents/commit/b977a2328d2517c5e5c26a9364b3577724e7eb33) | 1 | 3 |
| [43-layers](https://github.com/Drefetr/open-math-agents/tree/4c07b64aa2b3f0b05aafe5ab630c614d38f8db34/RamseyRelative/Parallel/43-layers) | [4c07b64aa2b3](https://github.com/Drefetr/open-math-agents/commit/4c07b64aa2b3f0b05aafe5ab630c614d38f8db34) | 1 | 6 |
| [44-links](https://github.com/Drefetr/open-math-agents/tree/83df292fb125e48f99f0a7de09a2853d9714146d/RamseyRelative/Parallel/44-links) | [83df292fb125](https://github.com/Drefetr/open-math-agents/commit/83df292fb125e48f99f0a7de09a2853d9714146d) | 1 | 6 |
| [45-search](https://github.com/Drefetr/open-math-agents/tree/06b826e5528a1aaa617557ad6220bb524fdff29a/RamseyRelative/Parallel/45-search) | [06b826e5528a](https://github.com/Drefetr/open-math-agents/commit/06b826e5528a1aaa617557ad6220bb524fdff29a) | 1 | 20 |
| [46-referee](https://github.com/Drefetr/open-math-agents/tree/5eaed5a29bcbd59027fc564301c6385ff4f6aa61/RamseyRelative/Parallel/46-referee) | [5eaed5a29bcb](https://github.com/Drefetr/open-math-agents/commit/5eaed5a29bcbd59027fc564301c6385ff4f6aa61) | 2 | 13 |
| [47-lean](https://github.com/Drefetr/open-math-agents/tree/60548606f9a36fb06b48ee57ce06d75a68ba2df0/RamseyRelative/Parallel/47-lean) | [60548606f9a3](https://github.com/Drefetr/open-math-agents/commit/60548606f9a36fb06b48ee57ce06d75a68ba2df0) | 1 | 15 |

## 6. Next implications

**Bridge.** For a minimum-marked distance-one failure, focus on 40 §9 at one bare contact and three cover vertices. The four removed labels leave a graph of cap $C-1$ by returning the root. The gap calculation forces it to be extremal with $M(C)-M(C-1)=4$. Can one use the simultaneous top and near demands of §9 and the multiple admissible sides to contradict this extremality? A smaller test at higher debt is the common-link equality $|B|+q=10$ of [Bridge §5](Bridge.md#5-from-several-actual-roots-to-a-comparison-without-preserving-a-side). For six-constraint partitions the first case left by [Six](Six.md) requires disjoint supports and two surviving noncolourable interiors.

**Edit cost.** Does any absolute budget buy a third vertex under the full three-root and pair hypotheses? The next concrete lower-bound test is an index graph of degree and independence $r>8$ satisfying [Eight §2](Eight.md#2-finite-projection-lemma) through budget $r-1$, or a modification of its loss estimate that still prices every insertion. A complementary question is whether forcing a nonadjacent successful pair changes the answer. The common-near argument in Eight specifically forbids such a pair.

Neither the general K₄-free comparison nor the separate problem allowing K₄ has been settled. No numerical threshold or priority claim is made.
