# Shared exterior contacts at an alternating root

The universal repair question remains open. The results below hold
for every cap under the [one-bare alternating hypothesis](../Alternating/Split.md).
Choose one of the two signed sides on $N$ vertices. A repair
keeps the induced graph $J$ on the **same** $N-6$ exterior labels
and replaces the remaining six vertices by seven, giving a
triangle-free graph at cap $C$. The new boundary may use arbitrary
contacts unless a restriction is explicit. Write $b=C-1$. A top
is an independent $b$-set of $J$, and a near trace has size $b-1$.

## What now forces repair

1. **Anchor an entire shore.** Its two exterior rows already pay
   for two nonadjacent sites at cap $b$. Two distinct independent
   top transversals outside their union pay for the other five.
   If the two opposite rows still hit every top after removing
   their overlaps with the anchors, this always works or a path
   works when the trims coincide. Thus even one shore whose demands
   are all at the near level suffices. See [Completion](Completion.md).
2. **Use the opposite triangles on tops.** Instead of simply
   trimming each opposite row, cover the opposite-colour edges
   in its local link that occur in tops. Two feasible rows
   outside the anchors suffice even if the solutions coincide.
   In the coincidence case deleting any one point leaves a top
   transversal. Failure forces an odd alternating walk from a
   forbidden contact to a forbidden contact at some endpoint of
   **each shore of each sign**. See [Coupling §1](Coupling.md#1-a-necessary-alternating-walk-using-only-top-traces).
3. **Change all four rows.** One system of binary constraints
   can make every cross pair disjoint simultaneously on both
   signs. A different system, aiming only for three pairs on a
   chosen sign, reduces exactly to a pair of conflict graphs on
   the common host contacts. The systems are sufficient for repair.
   When every cross pair has at most one common exterior neighbour
   in the host, five marked exterior contacts at one link vertex
   suffice. With six, its two centres must be adjacent to obstruct
   the argument. See [Coupling §§2–4](Coupling.md).
4. **Use two choices at a single vertex.** Even when a third
   compatible cross pair is impossible, two admissible rows
   against one opposite row can give the two completions.
   See [Opposite](Opposite.md).

No transfer of arbitrary independent sets through rewiring is used.
Safety is invoked on the original host, or after explicitly proving
a new signing good.

## Limits of the constructions

* The [six-contact construction](Coupling.md#4-a-sharp-bound-when-every-pair-has-a-single-common-contact)
  forces the two centre colours at every vertex. It defeats all
  simultaneous attempts to separate three cross pairs using rows
  confined to host neighbours and obeying both ranks. It still
  admits a repair fixing every old adjacency off the root.
* For every positive integer $t$, a [different family](Restricted.md)
  needs exactly $t$ old deletions on **each** sign if old additions
  must stay inside the five remaining boundary vertices, even with
  arbitrary contacts for both fresh vertices. On the very same
  family a single new contact to an opposite-sign centre suffices
  without deletions. The proof gives a general test on the size
  $C-2$ traces through a neighbour of the bare vertex.

These are colourable hosts with prescribed signs. They separate
restrictions on the moves available to the proof. They provide no
positive-debt counterexample or Ramsey gap estimate.

## Remaining bridge

In a failure each choice of sign and anchor shore leaves at most
one independent transversal of the top list outside the two anchors,
even allowing points unrelated to the original host rows. Any
survivor is maximal independent there, has a private top at each
point and fails every path middle-row test in Completion §3. One
must combine these facts with the simultaneous walks and the
$C-3$ traces outside all four rows. Such a trace must contain an
opposite centre and must contain centres for both retained edges
if it misses the bare vertex's row. The forcing constructions
illustrate why the walks alone leave information unused.

The outstanding task is to construct seven sites over one of these
two labelled exteriors, or realise all the obstruction conditions
and exclude **every** such construction. Even an affirmative
one-root result here would leave repeated restoration along a
paid deletion series to prove. The numerical price certificates
and the case of hosts containing a K₄ are separate.

## Checks and Lean status

Run from the repository root with Python 3.10+ and the standard
library. The [recorded output](Checks.txt) uses these commands.

```sh
python3 -B RamseyRelative/Shared/completion.py
python3 -B RamseyRelative/Shared/opposite.py
python3 -B RamseyRelative/Shared/coupling.py
python3 -B RamseyRelative/Shared/restricted.py
```

[Anchored.lean](Anchored.lean) is a standalone **uncompiled proof
draft**. It uses the existing predicate cardinality interface.
The declaration `outside_pair_repair` composes `nonadjacent_iff`,
`outside_candidate` and `two_completions`. The separate declaration
`common_cover_erase` derives preservation of the top test after
erasing a point directly from the ambient safe cap and two
`TopCover` hypotheses. It assumes the common row was already a
top transversal. To finish the formal bridge, derive each initial
top hit by safe insertion, supply the anchors via `exterior_row`
and `same_shore_loss`, and handle the empty-top path case.
The implication-graph algorithms and the counting arguments remain
paper proofs with finite controls. No endpoint imports these files.

```sh
(
  set -e
  build=$(mktemp -d)
  export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
  (cd RamseyRelative/DegreeThree && lean -o "$build/Candidates.olean" Candidates.lean)
  (cd RamseyRelative/Alternating && lean -o "$build/Two.olean" Two.lean &&
    lean -o "$build/Split.olean" Split.lean)
  (cd RamseyRelative/Shared && lean Anchored.lean)
)
```
