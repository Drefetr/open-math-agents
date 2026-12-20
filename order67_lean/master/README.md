# The order-67 master theorem

[Master.lean](Master.lean) proves the **conditional** order-67 instance of
`erdos_151.variants.cliqueFree_four`. The seven graph inputs and one Ramsey
inequality below are open. Several inputs contain families of theorems.
The result makes no claim about other orders.

```lean
import order67_lean.master.Master
open Erdos151.Order67

#check Master.master67
#print axioms Master.master67
```

The [consumer](Consumer.lean) applies the theorem to the eight arguments
and checks the resulting type independently.

```lean
∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
  G.cliqueTransversalNumber ≤ 67 - Erdos151.H 67
```

Here `Erdos151.H 67` is the Ramsey function. In case names such as H34,
the number counts high vertices, those of bare degree at least six.

## What the proof does

1. [Lower.lean](Lower.lean) derives at least 33 highs in the original
   capped noncolourable graph. It uses the endpoint through 25, then a
   completion among existing highs that preserves the count and marked
   graph. At 26, `live26` proves that the same cap-nine and cap-ten floors used at
   32 suffice for all 13 possible deletion indices. It feeds
   `WaveCheck.exclude26` without a separate `Elementary` argument.
   The comparisons
   at 27–31 share the same links and losses on the same graph.
   [Selection.lean](Selection.lean) matches all 15 H32 selection cards
   with their endpoints, modes, fees and savings. It supplies the selection
   field of the graph inequalities.
2. [Core.lean](Core.lean) passes to a reduced host on the same labels.
   The high count can increase. The proof first derives the ceiling of
   40 using the early inputs, then invokes the late inputs to obtain
   witness order at least 28 and the ceiling of 39. The original and
   reduced graphs remain available to every case.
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
5. `noObstruction` combines these cases. For a colourable marked graph,
   the comparison yields a safe set of size `H 67` directly. Otherwise,
   exclusion of a capped obstruction gives a safe set of size at least 14.
   Thus the symbolic conclusion uses only `H 67 ≤ 14`. The separate
   theorem `bound53` uses the opposite inequality `14 ≤ H 67`.

## Open proof obligations

| Argument | Required proof or data |
|---|---|
| `upper` | Establish `Erdos151.H 67 ≤ 14`. A verified triangle-free graph on 67 vertices with independence number at most 14 would suffice. |
| [Endpoint25.Safe25](../endpoint25/Bridge.lean) | Supply the historical safe-fourteen theorem for at most 25 highs. The adapter is proved. The historical theorem is still an argument. |
| [Local](Lower.lean) | Supply [Review.Early](../review/Order67Review.lean) for private groups, prescriptions and the Round 13 catalogue, plus the density and prescribed-path local tables. |
| [Lower](Lower.lean) | Supply [Nine and Ten](../comparisonfloors/Small.lean), room and contacts for 26–29, the deletion plan at 26, the 30–31 ceiling, and common data for the comparison and price bounds. Both inequalities at 27–31 remain open. H32 needs four other graph inequalities and the signed price bounds. |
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
rebuilds the six focused prerequisites and all seven Lean files in this directory,
and checks the consumer. An axiom report concerns the proof under its
stated hypotheses. It does not discharge those hypotheses.
