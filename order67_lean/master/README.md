# The order-67 master theorem

[Master.lean](Master.lean) proves the **conditional** order-67 instance of
`erdos_151.variants.cliqueFree_four`. The Ramsey upper bound is proved.
Seven graph inputs remain open. Several inputs contain families of theorems.
The result makes no claim about other orders.

```lean
import order67_lean.master.Master
open Erdos151.Order67

#check Master.upper67
#check Master.master67
#check Master.master67_of_safe25
#print axioms Master.master67
```

The [consumer](Consumer.lean) checks both routes with seven arguments
and verifies the resulting type independently.

```lean
∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
  G.cliqueTransversalNumber ≤ 67 - Erdos151.H 67
```

Here `Erdos151.H 67` is the Ramsey function. In case names such as H34,
the number counts high vertices, those of bare degree at least six.

## The Ramsey inequality is proved

[Circulant.lean](Circulant.lean) proves `Master.upper67 : Erdos151.H 67 ≤ 14`
with no hypotheses. Label the vertices from 0 to 66. Join two vertices
when their difference modulo 67 is in the set ±{1, 5, 12, 19, 22, 28, 30}.
The positive differences are encoded in the mask `0x4408120a050481022`.
No sum of two allowed positive differences is allowed, ruling out
triangles by ordering the three vertices.

Translate a nonempty independent set by subtracting its least label. Its
cardinality and all positive differences are preserved. Removing zero
and its neighbours leaves 52 candidates for at most 13 further vertices.
[Search.lean](Search.lean) pairs adjacent candidates to bound an independent
set. Where the pairs give an insufficient bound, the search checks both
omission and inclusion of the first vertex. Inclusion removes its forbidden
neighbours. Running out of depth requires a successful cover. Lean proves
the checker sound for arbitrary difference masks and evaluates this
instance in the kernel. No external search result enters the proof.

## How the graph arguments fit together

1. [Core.lean](Core.lean) reduces an obstruction to a completed graph
   with no admissible signing. `master67` only needs a contradiction
   through 25 highs on such graphs. Completion implies closure among
   existing highs, so [Lower.lean](Lower.lean) applies at 26–32.
   After deriving at least 33 highs on the reduced graph, the proof uses
   it as its own predecessor via two empty reduction paths. The actual
   original graph may have fewer highs. The alternative
   `master67_of_safe25` uses the historical safe-set theorem on the
   original graph, then transfers its lower bound by monotonicity.
2. [Room.lean](Room.lean) supplies the exterior selection at 26 or more
   highs. A witness of order at most 15 leaves 52 or more exterior
   vertices. Reserve 26 highs. Among the remaining vertices choose a
   15-set with the fewest internal edges. If it contained a witness of
   order r, each of eleven unused vertices would have at least r−6
   neighbours in the witness by the exchange argument. The witness
   can send at most 5r edges out, contradicting 11(r−6) > 5r for r ≥ 12.
   Highs cannot belong to a witness, so the chosen 41-set is colourable.
   The early catalogue then rules out the small witness, supplying
   `Room` for the order-27 transfer. At 26, `live26` uses the same
   cap-nine and cap-ten floors as [Selection.lean](Selection.lean) at
   32. The comparisons at 27–31 share the same links and losses.
   The proof establishes the ceiling of 40 before using the late local
   inputs that give witness order at least 28 and the ceiling of 39.
3. [Reduced.lean](Reduced.lean) splits the reduced range. At 33, excess
   18 forces every witness to equal the induced marked graph on the active
   set. At 34, membership in the repaired 140-cell table implies excess
   at most 22 and hence spanning. The table proof uses the actual internal
   bare count throughout.
4. For 35–39, [History.lean](History.lean) constructs a legal greedy
   deletion sequence of length `j`, maximizing current degree plus bare
   degree among live vertices. It proves `1 ≤ j`, `j + 27 ≤ a` and
   `18 + 8*(j - 1) ≤ E`. The proof allows critical edges between surviving
   vertices to disappear. `realize` identifies the exact graph coordinates
   and proves `18 ≤ E ≤ e ≤ D` and `D = e + c + u`, with union excess
   `E`, induced excess `e`, active debt `D`, marked crossing count `c`
   and active degree shortfall `u`. The five checked ledgers comprise
   9,734 keys and 88,877 key–X pairs. H40 is already excluded.
5. `coreReduced` and `noObstruction` combine these cases. For a colourable marked graph,
   the comparison yields a safe set of size `H 67` directly. Otherwise,
   exclusion of a capped obstruction gives a safe set of size at least 14.
   The proved upper bound now gives the symbolic conclusion. The separate
   theorem `bound53` uses the opposite inequality `14 ≤ H 67`.

## Open proof obligations

| Argument | Required proof or data |
|---|---|
| [ReducedEndpoint](Core.lean) | Exclude a capped, K₄-free, noncolourable completed graph with no admissible signing and at most 25 highs. The stronger [Endpoint25.Safe25](../endpoint25/Bridge.lean) also suffices via `master67_of_safe25`. Both remain open. |
| [Local](Lower.lean) | Supply [Review.Early](../review/Order67Review.lean) for private groups, prescriptions and the Round 13 catalogue, plus the density and prescribed-path local tables. |
| [Lower](Lower.lean) | Supply [Nine and Ten](../comparisonfloors/Small.lean), contacts for 26–29, the deletion plan at 26, the 30–31 ceiling, and common data for the comparison and price bounds. Both inequalities at 27–31 remain open. H32 needs four other graph inequalities and the signed price bounds. |
| [Local28](Core.lean) | Establish [Review.Late](../review/Order67Review.lean) on completed obstructions with no admissible signing in the 33–40 range. This includes order-27 enumeration and geometry, Hall tests and histogram bounds. |
| [At33](Reduced.lean) | Prove transport to the stated shape, then derive the simultaneous omission contradiction using witness equality. |
| [At34](Reduced.lean) | Prove membership after trimming, the initial bare bound and realization of each applicable price step on that cell. |
| [Terminal](Reduced.lean) | Prove that each real placement enters the ledger at its actual key and pure excess, then prove the [removal obligations](../partition/Table.lean) for each of the five slices. An empty residual ledger alone proves only the finite accounting. |

These declarations are the interfaces for further work. A proof of a field
should be applied at its consumer so the corresponding hypothesis can be
removed. The [computational manuscript](../../order67_unified_interval/manuscript/README.md)
gives the mathematical arguments and the provenance of the tables.

## Reproduce the check

Use Python 3.10 or newer with assertions enabled, Lean 4.33.1, the
[pinned revisions](../build/dependency_manifest.json) and a populated
Mathlib cache. Set `FORMAL` and `MATHLIB` to the two source roots and `LEAN`
to the compiler executable. From the repository root run

```bash
python3 -B order67_lean/master/check.py --formal "$FORMAL" --mathlib "$MATHLIB" --jobs 2
```

The default builds into a fresh temporary directory. It uses the
[threshold checker's focused imports](../threshold/check.py) with the
upstream definition of `H` and five intact pivot proofs. It verifies the
lower-price and H34 generated sources, builds the transitive dependencies
of the consumer, and checks each master theorem's axiom report against
`propext`, `Classical.choice` and `Quot.sound`. This focused check does
not build the entire historical project or import an open conjecture.

For a faster integration check, append `--reuse /path/to/object-root`.
This trusts prebuilt non-master project objects from the same checkout,
including the generated price modules. It still regenerates the inputs,
rebuilds the six focused prerequisites and all ten Lean files in this directory,
and checks the consumer. An axiom report concerns the proof under its
stated hypotheses. It does not discharge those hypotheses.
