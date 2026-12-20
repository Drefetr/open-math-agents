# Local Hall inequality for 27 vertices

**Status. The Lean proof is conditional on three finite graph statements in two cells of the private-group calculation.** Every step from these statements to the live `Exterior41.Hall27` type is checked. There is also an unconditional classification of how a violation would have to arise in any fixed exterior comparison.

The comparison and initial fetch were both `02424758be60e12bb98985a76fb1b838c0d8c092`. Reconciled through `dbf8f5bc2262cef58ec504eda49a6354e5998f62`. Intervening changes were in sibling directories. The only entry into the shared code is `order67_lean.exterior41.Exterior41`. No other local input, witness, high count, reduced record or hypothesis about active vertices enters the proof. The diameter field of `Local27` is available but unused.

## Public use

```lean
import order67_lean.hall27.LocalHall

open Erdos151.Order67
open Reduction LocalHall

example (d : TripleBound) (m : NoEightMasks) (q : NoFourBases) (G : Host) :
    Exterior41.Hall27 G :=
  hall27 d m q G
```

All new declarations are under `Erdos151.Order67.LocalHall`. The exact importing tests are in [Consumer.lean](Consumer.lean).

- [LocalHall.lean](LocalHall.lean) proves `table` and `hall27`. The next consumer is the Hall argument of `Exterior41.induced124`, between the local data and the separate histogram. At integration, supply this as the Hall input to the order-27 step. Only the last demonstration `ceiling` in the consumer uses a supplied `Histogram27`.
- [Hall.lean](Hall.lean) proves `local_bound` from `GroupTable` and `Local27`, even without a lower edge threshold. The conclusion is
  `269*(markedPairs G S - 216) + 257*barePairs G S + 185*shortfall G S ≤ 10623`.
  Here `bareEdges` is the difference in unordered counts between the ambient cut and inherited marks. `twice_bare` and `unordered_iff` identify the equivalent price `269*(2*I-216)+514*B+185*u`.
- `consequences` takes a Hall proof, `Local27 G S` and `125 ≤ edges (inherited G S)`. It yields `bareEdges G S ≤ 2 ∧ barePairs G S ≤ 4 ∧ mass G (complement S) S ≤ 101`. Three bare edges cost at least 10688. The mass uses the public `cross_mass` identity.
- Import [Maximal.lean](Maximal.lean) for an alternative route `hall_of_maximal_singles` and the unconditional failure theorems below. Import [EightNarrow.lean](EightNarrow.lean) for additional bounds on sparse 17-sets.

## What a failure would imply

[Exceptions.lean](Exceptions.lean) proves `caps_or_exception`, `failed_floor` and `failed_cut` without table hypotheses. Fix **any** good colouring of the inherited marks on the complement. If the inequality fails, some safe A inside S fails its floor. The comparison data, bare fibres and independent choices J are all for that very A and that colouring. Write d for its size, z for the size of W, c for the number of reached exterior positions, w for the clipped sum, j for the selected count, l for marked singles and P for bare singles. The only numerical possibilities are

| d | z | c | w | j | l | P |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 17 | 23 | 23 | 0 | 0 | 23 |
| 8 | 17 | 23 | 24 | 0 | 0 | 22 |
| 8 | 17 | 24 | 24 | 1 | 1 | 23 |
| 8 | 17 | 24 | 24 | 1 | 2 | 22 |
| 10 | 6 | 34 | 34 | 0 | 0 | 34 |

These are necessary conditions. No realisability is asserted. In the ten-anchor row every reached position is a bare singleton.

Moreover `failed_maximal` proves that **no further vertex of S can be added safely**. A score increase above 96 fifths at a contact requires a previously unreached bare hit. These hits at the new anchor form an independent set missing all old anchors, so there are at most 13−d. Thus `insert_cap` bounds the gain by 480+24(13−d) fifths. At eight anchors this is too little to reach the proved degree-nine floor after a failure. At ten the score would be 4080 fifths and the gain at most 552, below the required 4680 in total. The enlarged sets have sizes nine and eleven, where the floors are unconditional.

Consequently one can instead prove `Hall27` by bounding P by 21 and 33 on maximal safe eight- and ten-sets in the threshold case. This alternate sufficient hypothesis in `hall_of_maximal_singles` is open. It is independent of the three inputs to `hall27`.

## The 40-position calculation

[Base.lean](Base.lean) defines L by ambient adjacency inside S, including both labels. Its safety follows by restriction of a neighbourhood. The marked degree assumption gives inner degree at least eight, the cap gives at most thirteen, and an exterior contact forces at most twelve. [Groups.lean](Groups.lean) proves `forty` and `private_floor` for the actual complement. It uses the shared comparison and safety lemmas on that complement. No transfer from a selected 41-set is required.

[Choice.lean](Choice.lean), [Gathering.lean](Gathering.lean), [GroupContacts.lean](GroupContacts.lean) and [GroupRows.lean](GroupRows.lean) give independent marked selections at each anchor with 5j ≥ 2l. W consists of unreached and selected vertices. Each bare-single group is independent. An independent subset of W and i groups can be augmented by the other d−i anchors. Its order is at most 13−d+i. The budget b sums the greater of one and each group's size, allowing a unit even at empty groups. In particular l+P ≤ 2j+b.

The score in fifths is 60(c+w)−24l. By `q_base`, q=c−j=40−z. By `clip_singles`, w=2c−l−P, so w ≥ max(q,2q−b). [Floors.lean](Floors.lean) verifies the following minima in unscaled points by `floor_bound` and `floor_values`. The maximum z column is unconditional, including `alpha_five` in [Eight.lean](Eight.lean). The general slot bound is d·min(5,14−d). At (8,16) this is **40**, and q=24 already suffices.

| d | Maximum z | Floor | Exceptional budgets used at decreasing z |
|---:|---:|---:|---|
| 8 | 17 | 576 | 21 at 17, open |
| 9 | 13 | 696 | 23, 26, proved with 18, 26 |
| 10 | 8 | 828 | 27, 30, 33, proved with 24, 30, last open |
| 11 | 5 | 936 | 27, 30, proved with 22, 26 |
| 12 | 2 | 1080 | General slots suffice |
| 13 | 0 | 1284 | General slots suffice |

The charge inequality in [Charge.lean](Charge.lean) follows by applying the extension bound to a neighbourhood. [Nine.lean](Nine.lean) and its dependencies exclude three disjoint masks at orders 12 and 13. [Eleven.lean](Eleven.lean) charges each full group. [Ten.lean](Ten.lean) proves the eight-position bound. The seven-position proof `ten_seven` avoids the historical family enumeration. A budget over 30 requires at least one group of four and at least five triples that have no repeated hit on W. Each such triple must have a repeated hit on the group of four, by [QuadLink.lean](QuadLink.lean), [TenShort.lean](TenShort.lean) and [QuadEnd.lean](QuadEnd.lean). Its capacity is at most two by [Seven.lean](Seven.lean).

## Missing finite proofs

Each statement quantifies over finite triangle-free comparison data independently of the ambient G. The historical tests below are evidence. None enters Lean as an axiom or as a computed verdict.

1. **TripleBound** in [EightTrial.lean](EightTrial.lean). For every `Eight.Trial`, the edge count on D plus the two masses from A and B to D plus the number of forced cross edges must be at least 30. D has eight vertices with independence number at most three, P is a designated independent pair, and A and B are disjoint independent triples. Each prescribed demand needs a pair of disjoint neighbourhood masks. A unique such pair forces the corresponding edge. `Eight.Trial.root` finds a degree-two root with five remaining non-neighbours of degree two in their induced graph. The next proof is an exhaustive labelling and mask argument for this shape, as illustrated by [EightTrial.py](EightTrial.py). The checked path is `star_bound` then `density17` in [EightDensity.lean](EightDensity.lean). Deleting the three degree-four vertices accounts for ten more edges. The goal is at least 40 edges on W. Separately `density76` gives at least 38 unconditionally and `narrow_star` restricts the 38- and 39-edge cases. The corresponding historical input is the 17-vertex part of `order67_exclude44/privateBases.cpp`.
2. **NoEightMasks** in [EightCharge.lean](EightCharge.lean). Exclude an `EightMasks` partition on a 17-vertex W of independence number at most five and at least 40 edges. Three disjoint independent masks leave R. The sorted size profiles (R, first, second, third) from `EightMasks.profile` are (5,4,4,4), (6,3,4,4), (7,2,4,4) and (7,3,3,4). Every vertex of R has degree five in W. R has independence number at most three and adjoining any one mask gives at most four. At order seven R contains an isolated edge and a 2-regular five-set. This is the zero-charge triple obstruction in `integration/round3/PrivateGroups.cpp`. Together with the density proof this feeds `eight_charge` and gives b ≤ 21.
3. **NoFourBases** in [SixShape.lean](SixShape.lean). Exclude four independent groups of four on six base vertices with three to five base edges. Each group covers the base with at least eight contacts. No base vertex is isolated or has a square among its non-neighbours. [TenTrial.lean](TenTrial.lean) specifies the independent-set demands, triangle prohibition and per-vertex capacities. [TrialMinimal.lean](TrialMinimal.lean) proves that one may restrict to essential cross edges, each uniquely meeting some demand of size six. The missing family check corresponds to n=6 in `order67_exclude44/fortyTwo.cpp`. The next consumers are `noFourMinimal_of_bases`, `noFour_of_minimal` and `six_bound`, giving b ≤ 33.

## Incidences and cancellation

[Insert.lean](Insert.lean) proves the gain bound 120(13−p) in fifths, including the 84 for promotion of a marked singleton. `pay5_exact` checks all 25 admissible degree pairs by cleared multiplication. `credit_budget` treats zero room separately. A degree-13 root has no exterior contacts. Each internal bare incidence reserves 15 fifths per exterior contact, at most four contacts, hence at most 60 fifths.

[Loss.lean](Loss.lean) and [Prefix.lean](Prefix.lean) prove the overlap loss and sorted-prefix inequalities by counting and exchange. [Columns.lean](Columns.lean) proves all ordinary patterns by the three upper bounds 27, 12d−86 and 5d−23 on the price. [Pairs.lean](Pairs.lean) handles two bare contacts by common-neighbour count, the two possible insertions, and one or both insertions blocked. In the doubly blocked one-overlap case both degrees must be nine. The one-sided ordered pair (10,9) needs the full three units.

In [Sum.lean](Sum.lean) `score_transpose` and `contact_transpose` exchange sums on genuine incidences. `root_cancel` cancels the surplus and uses the bound 349−269(d−8)−185σ. `degree_excess` gives Σ(d−8)=2I−216+2B. The two directed allowances total 24B points, so 2·269−24=514. The constant is 27·349+40·30=10623.

## Verification

From the repository root with the pinned Lean executable on PATH, run

```sh
LEAN=lean python3 -B order67_lean/hall27/check.py
```

The exact local invocation was `TMPDIR=/dev/shm LEAN=/tmp/l03pin/bin/lean python3 -B order67_lean/hall27/check.py`. The driver checks Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, recursively builds only the consumer imports in a temporary directory with one worker and warnings as errors, rejects unchecked local modules and audits transitive axioms. It needs no broad build. The importing consumer checks the exact field, unordered equivalence, both directions of a factor-of-two error, saturation, the payment boundary, exceptional rows and the 101 boundary.

The final clean serial run checked 79 modules, including all 46 local Lean files, in 97.30 seconds. All 43 axiom reports used only `propext`, `Classical.choice` and `Quot.sound`. An earlier run was killed in the shared arithmetic module. The successful retry rebuilt from scratch.

For external comparisons run from a checkout containing the research sources

```sh
python3 -B order67_lean/hall27/EightTrial.py
python3 -B -c "import runpy; runpy.run_path('order67_unified_interval/by_high/H39/I27.py')['hall']()"
(cd order67_unified_interval/integration/round3 && python3 -B Private.py)
```

The two-triple replay took 0.21 s. Rooted ten- and eleven-edge bases gave respectively 48 and 25 triples, with 18 and 17 designated pairs. Four compatible choices up to the script's ordering survived, all at price 30. The independent Hall replay checked 101,373 ordinary patterns and the exceptional pairs in 0.26 s. The private-group replay took 40.21 s, matched the historical digest, rejected all 319,575 seven-position lists and reproduced 48 original and 522 crossing floors. Replays ran with assertions enabled. No generated table or solver output is imported into Lean.

Source paths below use U = `order67_unified_interval`. The derivations follow `U/by_high/H39/I27.md`, `U/hall/Order67HallStreams.md`, `U/inactive_recurrence/Coverage.md` and `U/integration/round3/Private.md`. The archived Round 17 bundle was verified and recovered separately at `1a9cb153674c52b2dcffd1f548fa3be8e15a7915`. No historical file replaces a live import.

| Source | SHA-256 |
|---|---|
| U/by_high/H39/I27.py | `3078d4da2ef211e9701b800447312b60c090fa2c8cb7c28f957fb9d947cda0d9` |
| U/integration/round3/Private.py | `da0e8ef48c54b3d91b3e4227b8156ae091579d5183a7831e95d73bf33ef7a5f6` |
| U/integration/round3/PrivateGroups.cpp | `7ec7eda351baa602c61d673856e0a559b10567e01e7990d9e5d1a68e683d9329` |
| order67_exclude44/privateBases.cpp | `a80b1b2b5a5deb8ed7b3248afe5cea3db19a6e014613c725ccc07fd55a6397e9` |
| order67_exclude44/fortyTwo.cpp | `76fca8c417055e515917439d23714190b2c44007ee0747e82ce0711c7261e580` |
