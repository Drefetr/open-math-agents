# Lean 23 · Individual prescribed-path rank

**Conditional result.** The graph reduction, free-edge rank, signed prices, omitted-set inequalities and final endpoint summation are checked. The theorem from `K4Free G` and `Cap G` alone remains open. The first missing proof on the uniform route is the unlabelled eight- and nine-link census. There are also labelled and pivot coverage obligations below. The Python and C++ replays contribute no proof terms.

The initial fork tip was `2746c6e9dcff5eba1873382b86a20ce4f1bf4e73`, four commits after Lower33 at `6be97b7fe59748a78929ef85a2ca8cd6c7f404a1`. The checked inputs include the subsequent Lean 13 restoration work through fork tip `462349c6f6a0d11d0657b4c6a967ee9fab45f5d2`. The Lower33, integration, reduction, witness and exterior41 interfaces are unchanged from the comparison commit. No global completion or later high-count exclusion is used.

## Public interface

Import `order67_lean.pathrank.Main` for the three witness-specific inputs, `order67_lean.pathrank.Bands` for separate consumers or `order67_lean.pathrank.Numbering` for the local census route. All declarations are under `Erdos151.Order67.PathRank`. [Consumer.lean](Consumer.lean) checks the following types against the live definitions.

```lean
open Erdos151.Order67 Erdos151.Order67.Reduction Erdos151.Order67.Exterior41
open Erdos151.Order67.PathRank
variable {G : Host}

example : K4Free G → Cap G → Certificates G → Lower33.RankBound G := rankBound
example : K4Free G → Cap G → LocalTables → Lower33.RankBound G := rankOfTables
example : K4Free G → Cap G → Band G 26 28 16 → Band G 29 31 18 →
    Lower33.RankBound G := rankOfBands

example (k : K4Free G) (cap : Cap G) (cert : Certificates G)
    (bad : ¬ Colourable (marked G)) (floor27 : WitnessCore.OrderFloor G 27)
    (density : (supportSize G : Int) < 2 * Lower33.exc (Lower33.J G)) :
    18 ≤ Lower33.exc (Lower33.J G) :=
  PathRank.atLeast18 k cap cert bad floor27 density

example (k : K4Free G) (cap : Cap G) (cert : Certificates G)
    (bad : ¬ Colourable (marked G)) (e : Lower33.exc (Lower33.J G) ≤ 18)
    (span : ∀ Q, Witness G Q → order Q = supportSize G) :
    supportSize G ≤ 28 ∨ 32 ≤ supportSize G :=
  PathRank.skipMiddle k cap cert bad e span
```

Here `Certificates G` means exactly
`∀ Q, Witness G Q → 26 ≤ order Q → order Q ≤ 31 → Lower33.exc Q ≤ 18 → Inputs Q`.
The conclusion for this same Q is `64 * (order Q : Int) ≤ 102 * Lower33.exc Q`. The proof uses only marked-subgraph inclusion, minimality, K₄-freeness and the ambient degree bound derived from Cap, in addition to the explicit tests. Degrees, supports and triangles are computed in Q or H as indicated. Isolates stay on the original 67 labels. There is no assumption equating Q to the marked graph induced on the union of supports, or its excess F to e or to the full active excess including crossing marks.

`Band G a b f` specialises the same input requirement to orders a through b and excess at most f. `exclude16` and `firstBand` need only `Band G 27 31 16`. `exclude18` and `secondBand` need only `Band G 29 31 18`. The contradictions remain conditional. The two consumers use the same additional hypotheses as above. Order 26 is needed for the full bound. `rankOfBands` includes it explicitly and uses evenness of F to skip F = 17. The order floor, density and spanning arguments belong to the consumers. This work has no dependence on Lean 22's density conclusion.

## Open proofs and where to resume

[Main.lean](Main.lean) gives the smaller witness-specific interface. The three fields of `Inputs Q` are as follows.

1. **admission** requires `SeedAdmission Q` at supported centres of degree at most nine. It supplies one numbering, heavy mask and legal light-pair schedule proving the listed paths hit every surviving word. It has no price or accepted-mask premise.
2. **placement** requires `PivotCensus H x y z` only for a prescribed path core with an omitted light neighbour at an eight- or nine-centre. For each eligible outside pivot, provide `RowPlacement` if the residual has at most nine vertices, satisfies the row limit, contains a triangle and passes `ResidualTest`. This is needed only through order 19. The head and exceptional row constructions must cover every placement, including the designated positions.
3. **prices** requires `RawCover H X ∧ TenFew H X` in the same setting, only when `19 ≤ order H` and `order H + 2 ≤ order Q`. RawCover requires an eight- or nine-chart with the correct mask, without any path test. TenFew requires the 3848 estimate at an outside ten with at most three heavy neighbours. All of X is heavy. Both fields receive the proved `Failure.Critical H X`.

[Numbering.lean](Numbering.lean) gives a sufficient uniform route, `LocalTables`. Its five obligations isolate exactly what a shared catalogue implementation could supply.

| Field | Missing work | Checked bridge |
| --- | --- | --- |
| `census` | For every graph on Fin 8 or Fin 9 satisfying `Shape`, give a permutation onto a matrix in the book. The replay counts 7 and 61 representatives. Start with the order-eight isomorphism proof. | `number` constructs the actual link, proves triangle-freeness, degrees in [2,d−4] and the one-uncut-edge obstruction, then transports a relabelling to a `Frame`. |
| `words` | For each such numbered link of a minimal obstruction, prove mask membership and `Projection`. Transfer the candidate screens and the stable word tests, including designated strings and permitted permutations. | `Frame.mask`, `Frame.chart`, `WordTest.admission`, `Projection.forces` and `SeedAdmission.cover` use the same numbering. The last step uses `R13.Sieve.actual_survive` for every finite schedule, including repetitions. |
| `masks` | Prove membership of the prescribed heavy mask at an outside eight or nine. Include all fixed chords among the choices tested. | `MaskTest.raw`, `PathCore.critical`, `PathCore.pair_survive`, Lean 13's `Critical.two`, `strong`, `light_codegree`, `pair_test` and `endpoint` apply without a degree bound on the prescribed vertices. |
| `tens` | Prove `TenFew` for critical prescriptions. Enumerate or eliminate only scores above 3848 when at least seven neighbours are outside lights. | `tenMany` and `TenFew.all` close the rest by double counting and Mantel. |
| `pivots` | Certify orientation coverage, exceptional row choices and transport to every relevant labelled residual. | `blue_partition`, `residual_test`, `HeadRules.rows`, `RowPlacement.blue`, `exceptional_rows`, `PivotCensus.test` and `PathCore.of_nine_positions`. |

The uniform route has stronger quantifiers. It can be bypassed by proving the three fields at the specific witness. In particular, a 65-edge floor for a failed prescription cannot replace the placement and mask tests. Lean 13's `RootTests` also contains a contact condition `Sees` which is unavailable at arbitrary outside centres here. The Round 13 order-specific `AllCaps` is absent.

## Proof and sources

All paths in this section are repository relative. The main source is `order67_unified_interval/simultaneous_selection/round5/PathRank.md`.

* **Core.lean and Restoration.lean** follow `order67_unified_interval/critical_transfer/RoundTwo.md` and `round3/Local.md`. For a failed induced path xy, yz at v, minimise the edges of H inside Q minus v subject to retaining both edges and failing the prescription. An unrestricted good colouring of Q minus v exists by minimality of Q. Restrict it to H. Deleting any free edge or outside star keeps the two prescribed edges, so minimality of H gives a good prescribed colouring. Deleting a path edge leaves at most one prescription. Restrict the unrestricted colouring and interchange colours to match it. This proves full prescription criticality. A split with at most one uncut edge would restore an outside star. Thus outside degrees are at least eight, every free edge has two common neighbours and a light neighbour u missed by the path cannot remain because it lost v. Both path edges meet triangles. The two endpoints have degree at least five and the middle at least four. True means blue in Lean, and `blue_iff_red` transports the historical red convention.
* **Pivot.lean, Partition.lean and Relax.lean** follow `order67_unified_interval/critical_transfer/Path17.md`, `Path18.md` and `round3/Path19.md`. In a K₃,₃,₃ choose a free triangle with one vertex in each class. One vertex misses the middle and its link contains K₃,₃, precluding degree eight. At order 19 the three path positions have degree sum at most 35, costing four path incidences. The sixteen outside vertices would require at least 32 contacts if all were light, by the outside diamond restriction. This forces a pivot of degree at least nine. The argument works for N ≥ 29, including N = 31. The count of thirteens in Q is at most two by `5076 count₁₃ ≤ 2020F − 760N` using the eight- and nine-link tests and the analytic 484 bound per spoke at larger degrees. This relaxation is for Q only. In H the analogous relaxation would increase the coefficient of outside excess from 1524 to 2020 and weaken the drop estimate.
* **Rank.lean, Gain.lean and Ten.lean** use `order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/TenPrice.md`. `prescribed_rank` restricts the integer elimination argument to free edge coordinates. If the dimension exceeded the triangle count, remove the nonzero coordinates, use minimality keeping both prescribed edges and restore by sign. Thus `edges H − 2 ≤ triangles H`. Let W be the supported vertices off X and L their excess in H. Summing the mixed prices gives `1524 L ≥ 760 |W| − Σ_X pathCost`, where `pathCost = 104t + J − 156(k−i)`. Only outside eights are light. The ordered link count is 2t. At a ten with q heavy neighbours, transferring 22 per heavy common neighbour yields cost at most `4840 − 304q + 11q²`, at most 3800 for 4 ≤ q ≤ 10. Larger degrees are analytic. Path gains use 258 for k = 4, 204 for an endpoint at k = 5, then `104 floor(k²/4) + 120(k−i)`. These weaker bounds suffice under a strict violation of the target. The resulting `lightCovered` theorem is conditional on that violation. It does not assert light coverage in the nonviolating F = 18 cells at N = 26–28.
* **Accounting.lean, LightEdges.lean, Dense.lean, Eleven.lean, Drop.lean and Assemble.lean** implement the omission proof using `order67_unified_interval/active_contacts/Deletion.md`. For T equal to the support difference, r its size and m its internal edge count, `Δ = 8r + 2Σ_T(d_Q−8) − 2m`. At a path vertex K is its induced degree in Q off T, so k ≤ K ≤ 12. The proved loss inequality is `F − Δ ≥ L + Σ_X(K−8)`. At r = 2 the upper bounds are 13 for two lights and 15 otherwise. At three the upper bound is 17. For r ≥ 4 it is 20, improving to 19 for |W| ≥ 17. The lower bounds use Turán, the light diamond, heavy-pair cuts and the induced light-link estimates. At eleven with h heavy vertices, treat h = 0 by the light graph and h = 1,2,3 by the pair constraints. For h ≥ 4 sum k²−t, giving `22m − 440 + 2(11−h) ≤ 11m`. The combined bound m ≤ 34+h for positive h suffices since |W| ≥ 17 at eleven. `noDrop` and `reject_omission` discharge all r through eleven.
* **Seeds.lean, Data.lean, Forcing.lean, SeedSlack.lean, Light.lean, LinkCap.lean and Endpoints.lean** use `order67_unified_interval/critical_transfer/round3/{Seeds.py,Cascade.md}` and `order67_unified_interval/simultaneous_selection/transition/{No13.py,No14.md,No14.py,RoundTwo.md}`. The generator starts with the seven and 61 links, imposes light codegree and diamond filters, local slack, forbidden nine labels, triangle restorations, stable light-pair recolouring and the opposite-end check. Extraction precedes every order-specific test. It projects away the slack and mandatory-large fields and groups identical adjacency and path lists. The 6,591 masks in 281 groups are checked in the kernel. `checkedSlack` verifies the original mixed prices before the path test. `checked_light` and `lightLink` give the diamond, pair and induced subset bounds. `Group.accept_iff` requires each listed path to contain every unmarked position. The final fees are (0,0,8), (14,14,11,8), (0,0,0,0,8) at codegrees 2,3,4. The graph transfer counts common neighbours with the chart numbering. Each supported vertex contributes at least `64 − 102(d−8)`, using −14d at d ≥ 10. `cancel` and `endpoints` sum the opposite signed charges.

## Replay and finite exceptions

Run from the repository root with Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.10 or newer, g++ with C++17 and assertions enabled. Set `LEAN` to the pinned executable when it is outside PATH. The focused driver creates a fresh private build tree, follows only imports reachable from Consumer and checks every module serially with `-j1 -s65536 -DwarningAsError=true`. It checks LF-normalised input hashes, regenerates Data.lean in memory and checks all axiom reports against propext, Classical.choice and Quot.sound.

```sh
python3 -B order67_lean/pathrank/check.py
python3 -B order67_lean/pathrank/exceptions.py
(cd order67_unified_interval && python3 -B simultaneous_selection/round5/PathRank.py)
(cd order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30 && python3 -B TenPrice.py)
```

The clean run checked 81 pinned inputs, 75 Lean modules (25 in this directory) and 71 axiom reports, including 23 from the importing consumer. The build took 141.61 s and the complete driver took 157.91 s. Only the three permitted axioms occurred. The separate README examples also compiled.

For intentional regeneration use `python3 -B order67_lean/pathrank/extract.py` or `python3 -B order67_lean/pathrank/exceptions.py --write`. The unfiltered LF seed digest is `8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a`. The historical replay took 21.22 s, yielding 393 → 39 and 6,198 → 431. TenPrice took 29.27 s. Mutation in the focused driver changes the fee for p = j in {2,4} from eight to seven in a temporary copy. A real eight-link at mask 255 passes at total 64 and fails the mutated kernel decision. The consumer also rejects mask 254 for the same path list.

| (N,F) | 64N − 102F | Arithmetic outcome |
| --- | ---: | --- |
| (26,16) | 32 | excluded |
| (27,16) | 96 | excluded |
| (28,18) | −44 | passes this bound |
| (29,18) | 20 | excluded |
| (31,18) | 148 | excluded |
| (32,18) | 212 | outside the theorem |

[exceptions.json](exceptions.json) records the exceptional branches with zero-based adjacency masks. [exceptions.py](exceptions.py) adds reporting in private copies of the historical searches and uses the pinned TenPrice routines. Its verification replay took 45.45 s. The records are research data for the remaining proofs.

| Source under order67_unified_interval/critical_transfer | Run time excluding compilation | Results |
| --- | ---: | --- |
| path17.cpp | 7.59 s | 568,242 undefined-head and 245,407 arc trials, zero failures |
| path18.cpp | 7.84 s | 507,453 labellings, 4,567,077 and 15,515,026 trials. The 38 and 216 initial failures have fields i and j, with j = −1 for no head. The two pivot switches have i = 0,1 at the missing edge of K₃,₃,₃ minus one edge. B1 counts the possible splits. |
| inside8.cpp | 0.17 s | 22,691 labellings and 440,940 paths, zero failures |
| round3/Path19.cpp | 17.90 s | 507,453 labellings, one complete tripartite, 10 near-tripartite adjacent cases, two near-tripartite middle cases and two joined pairs |

At nine residual vertices `u` is the designated vertex. In adjacent cases A is the contact mask of the middle row. In middle cases A is the first witnessing split of the target mask. For the joined pair, rows 7 and 8 have mask 127 and A is 384. The near-tripartite residual has rows [124,412,483,483,483,413,413,126,126]. The complete case has the same rows with 01 restored. The noncomplete trials number 4,567,068 headless, 15,514,972 directed, 4,567,068 adjacent, 10,510,786 middle and 14,437,946 interior. Successful searches and exceptional case classifications still need kernel coverage.

At eight and nine the local mixed-price replay starts with 93 and 7,654 violations. Triangle tests leave six and 305, and pair recolouring leaves zero and four. `endpoint9` lists masks 250, 252, 474, 476 of score 2196, each rejected at position zero. At ten the historical slack-72 search checks 914 patterns and leaves 158 after the triangle test. For `TenFew` the precise post-triangle list at score strictly greater than 3848 is in `pair10`, with each pair giving mask and score. It contains one pattern at 16 triangles, one at 19 and 56 at 20. The historical pair test eliminates the larger set, using light twins in the five-cycle blowup at 20. Formalising this requires proving that every legal graph reaches the list or an earlier sound rejection.

## Route decision

The shortcut appears cheaper for the numerical part if the small-link census and restoration proofs are shared. The Lower33 audit projects a reduction from 120 noncolourable checks over 4,675,957 columns to 77 over 3,044,620 for the combined route. The prescribed pivot census is a substantial independent expense. Keep the historical H31 and H32 fallback until that coverage and the seed coverage are proved. Neither the original lower bound nor the threshold follows from this directory alone.
