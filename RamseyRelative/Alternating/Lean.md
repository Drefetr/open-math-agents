# Two fresh vertices and the common exterior

[Two.lean](Two.lean) is a standalone proof draft using the definitions and host lemmas in [Candidates.lean](../DegreeThree/Candidates.lean). No Lean compiler was available for a kernel check. Neither file is imported by a numerical endpoint.

## What the tests certify

Take $C=b+1$. For a triangle-free old graph $H[T]$ at cap $C$, the new vertices have old neighbourhoods $A,B\subseteq T$. Both neighbourhoods must be independent and each must meet every independent $C$-set of $H[T]$. The following extra conditions are necessary and sufficient together with these two tests.

| New pair | Additional condition | Theorem |
|---|---|---|
| Adjacent | $A\cap B=\varnothing$ | `adjacent_iff` |
| Nonadjacent | $A\cup B$ meets every independent $b$-set of $H[T]$ | `nonadjacent_iff` |

`two_iff` includes the old graph hypotheses on the right of the equivalence. It tests the actual extended adjacency relation. `weight` counts the old part by $m$ and adds one for each occupied fresh point. Instantiate $m$ with finite cardinality for the graph interpretation. The host arguments use the fresh insertion law `Counts m`. No attainment assumption is needed at either rank.

## Applying both signs

Use the same $T=F\setminus\{v\}$, five-point boundary $D=\{p\}\cup R_0\cup B_0$ and $N-6$ exterior $P=T\setminus D$ for each sign. By `split_two_iff`, to test rank $c$ against a neighbourhood, fix an independent boundary subset $U$ missing it. Check the exterior independent sets of size $c-|U|$ with no edges to $U$. Every one must meet the neighbourhood. This includes smaller exterior traces when several boundary vertices are used. A successful repair on either sign suffices. The sign and both neighbourhoods must stay fixed throughout all traces of that repair.

In the one-bare case let $A=\{p\}\cup R_0$ and $B=\{p\}\cup B_0$ be host-independent and cover all old host neighbours of $v$. All neighbours except possibly $p$ must be marked in the host. For independent enlarged neighbourhoods $A\cup L,B\cup R$ with $L,R\subseteq P$, `one_bare_iff` reduces the nonadjacent test to hitting every independent $b$-set of $H[P]$ by $L\cup R$. The proof uses ambient safety only on the original graph. The new neighbourhoods may overlap.

For any marked spoke $vw$, `exterior_row` shows that $N_H(w)\cap P$ is independent and hits all independent $b$-sets of $H[P]$. For distinct host-nonadjacent endpoints $w,z$, `same_shore_loss` shows that an independent exterior set $S$ missing both rows satisfies $|S|+2\le b$. Indeed, $S\cup\{w,z\}$ is side-independent and adjoining $v$ is safe. This works for either sign, regardless of the spoke colours. These row tests leave open the existence of a pair of enlarged neighbourhoods satisfying the full repair criterion.

## Kernel replay from the repository root

```sh
(
  set -e
  build=$(mktemp -d)
  (cd RamseyRelative/DegreeThree && lean -o "$build/Candidates.olean" Candidates.lean)
  cd RamseyRelative/Alternating
  LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}" lean Two.lean
)
```

The final commands in `Two.lean` request the axiom dependencies of the main theorems. The bridge from predicate cardinality to the repository’s finite graph types remains separate.

## Splitting the missing diagonal

[Split.lean](Split.lean) gives a separate proof draft for the diagonal construction. Write $d$ for the positive exterior cap, so the original cap is $d+1$. The theorem `split_repair` uses $d=b+1$ in its signature. Its letters $A,C$ denote the two endpoint rows, and $Y,Z$ their respective same-shore companion rows.

* `TwoRanks` tests all independent $d$-sets and the independent $(d-1)$-sets missing the companion row. The full endpoint rows pass by `exterior_row` and `same_shore_loss`.
* `split_iff` equates existence of disjoint retained rows passing these tests with a partition of $A\cap C$ alone. Given retained rows $L,R$, assign $L\cap C$ to the left and all remaining shared points to the right. Restoring every exclusive point enlarges each retained row, preserving its tests.
* `split_repair` assumes that partition exists. The two retained rows permit an adjacent pair at cap $d$ by `adjacent_iff`. On this core, `companion_candidate` gives two distinct transversals, $Y$ plus the right endpoint and $Z$ plus the left endpoint. Independence uses $Y\cap C=Z\cap A=\varnothing$, which follows from the two old side edges. A maximum missing one such transversal either misses its companion row entirely on the exterior or contains the other endpoint and supplies a forbidden near-maximum.
* The core serves as its own host for `two_completions`, with the fresh insertion law proved by `counts_weight`. The result is the five-vertex `Repair` certificate over the core. With finite cardinalities this gives order $|P|+7=N+1$ at cap $d+1$. The [conflicting demands](Demands.md) show that all four partitions can fail together.

To check both drafts from the repository root with Lean installed, run the following commands. No kernel replay was available here.

```sh
(
  set -e
  build=$(mktemp -d)
  (cd RamseyRelative/DegreeThree && lean -o "$build/Candidates.olean" Candidates.lean)
  cd RamseyRelative/Alternating
  export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
  lean -o "$build/Two.olean" Two.lean
  lean Split.lean
)
```
