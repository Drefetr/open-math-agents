# Six independent roots and the 25-vertex cut

**At order 25 the induced marked excess is at most 24, so a critical witness has at most 112 edges.** This removes both 114 and 113. The [contact proof](Contact.md) applies at all H in the interval, with the stated exterior colouring hypothesis. The [direct argument](Cheap.md) also removes all 20 restoration histograms at H=42, e=28. These are computer-assisted conclusions under the historical inputs. The higher weight conjecture about exactly six roots is unnecessary.

## Projection on the round-three input

Base 35a58112dc83945441280707cd9e1dd2ca34ee56 plus [hall at 96fccb6](https://github.com/Drefetr/open-math-agents/tree/96fccb65b0118e95225eca70b66634459e887db0/order67_unified_interval/hall). The three SHA-256 digests in [Frontier.py](Frontier.py) are unchanged. Apply the Hall e ceilings, then **only** replace the ceiling at a=25 by 24. Count distinct (H,a,E) groups, (H,a,E,D) states and (H,a,E,D,e,j) records. Here E belongs to the critical union and e to all induced marked edges.

| Scope | Groups before → after | States before → after | Records before → after |
|---|---:|---:|---:|
| Reduced | 390 → 379 | 6,551 → 6,404 | 39,502 → 38,273 |
| H=42 | 7 → 5 | 220 → 194 | 727 → 570 |

[Frontier.csv](Frontier.csv) carries all 3,922 records with a=25 and a keep bit. Every other baseline record survives this particular filter. At H=42 all 25 lows are active. The remaining E are 16,18,20,22,24. There is no conclusion here excluding 42 highs.

The origin join is unchanged by this cut. Its 119 origins, 187 states and 135,929 paired rows have a>25. Both stored floors are tight on 85 rows at (H,a,E)=(40,27,18) and one at (37,28,16). Neither orientation supplies the individual columns. The following incidence cuts can be applied once a candidate supplies them. They do not eliminate any of those rows on their own.

## Which six are justified?

[Weight](../five/Weight.md) at X≥77 forces a family of **six to eight** contributors of total weight at least 74. [Six](../five/Six.md) separately guarantees exactly six of total weight at least 66. A contributor has bare degree 10 to 13 and is pure in this reduction. Its weight is its ambient degree, while its degree inside the contributor graph can be smaller. The latter graph is triangle-free with maximum degree at most 13. The numerical bounds alone cannot guarantee 74 on six. Even 42 isolated vertices of weight eleven have X=84 and maximum six weight 66. This is a weighted population example only.

Using the [two-end floors](../../integration/TwoEnds.md), [FixedSix.py](FixedSix.py) certifies the following separate guarantees.

| Scope | X floor used | Weight on exactly six |
|---|---:|---:|
| H=42, E=16,18,20 | 79 | 66 |
| H=42, E=22 | 85 | 67 |
| H=42, E=24 | 87 | 68 |
| Tight H=40 | 80 | 66 |
| Tight H=37 | 85 | 68 |

Lower weights one unit at a time, removing a ten when it would become a nine, until the floor is reached. This preserves the graph hypotheses and any resulting six lifts to the original population. At those five floors there are respectively 2,401, 2,443, 2,429, 2,135 and 1,538 histograms. The forcing recurrence of Six leaves 0, 0, 6, 0 and 1 unchecked. On the six at X=87 choose two nonadjacent twelves from at least three. Of at least 37 weights ≥11, at least nine others miss both. Four independent ones suffice. The last exception at X=85 has populations (12,13,1,11) in ascending degree order. If no such six exists, enumerate neighbour populations at each root. Its six heaviest neighbours cannot suffice, nor can the forcing test succeed on its nonneighbours for the remaining five. Each thirteen must then see the unique twelve, which can see only five thirteens.

## Shared columns and outside pairs

[Incidence.py](Incidence.py) takes a full adjacency list and an ordered independent pure six S. The default threshold is 74. For i in S use the closed column N[i] once for the whole graph. For each centre v and nonempty index mask T write C(T) for the union of these columns. Require

    |N(v) ∩ C(T)| + 13 − d(v) ≥ |T|.

Otherwise T and N(v) outside C(T) form a safe set of size at least fourteen. The neighbourhood is safe, the roots are independent and there is no edge across the two parts. The 63 inequalities are equivalent by Hall to a matching with 13−d(v) universal dummy positions. The program checks that equivalence by a separate augmenting-path search, starting a fresh matching at each of the 67 centres.

For each pure outsider and each nonadjacent pair of pure outsiders, repeat the test for the outsider set together with every compatible submask, including zero. Compatibility means no edge to those selected roots. Each violation returns the centre, six-bit mask, additional vertices and a verified safe fourteen as a 67-bit mask. In [Incidence.csv](Incidence.csv) retain one witness per model, centre, number of outsiders and zero versus nonzero mask.

| Partial model | Six | Weight | Passed on S | Single alone | Single with roots | Pair alone | Pair with roots |
|---|---|---:|---:|---:|---:|---:|---:|
| [Overlap](../../hall/Order67OverlapHall.md) 1 | 24 25 26 27 28 61 | 66 | 4,221 | 0 | 469 | 186 | 6,431 |
| Overlap 2 | 24 25 27 50 62 64 | 66 | 4,221 | 0 | 536 | 166 | 6,850 |
| Circulant with two added edges | 0 1 2 12 13 14 | 74 | 4,221 | 20 | 568 | 978 | 10,636 |

The last four columns count failing (centre,mask,outsider set) tests, with possible repetitions of the same safe set. The new example has steps ±6, ±8, ±9, ±19, ±26, ±31 on integers modulo 67, plus edges (0,21) and (1,22). It is triangle-free. These examples demonstrate that even passing all 63 tests at every centre for a heavy six is insufficient. None is a critical host.

## Forbidden incidences for the three targets

[PureResidual](PureResidual.md) gives nine small-base extension tests. Its [252 rows](PureResidual.csv) contain actual mask witnesses for local projections. At a tested base size and cap, a missing key forbids the incidence. For example if a six leaves thirteen active positions without a bare pair, at most three pure outsiders can remain, and two independent ones with at most two contacts there must hit four distinct positions.

[RootMasks.py](RootMasks.py) provides `exact(a,columns)` on the actual six or eight active-neighbour masks of independent pure vertices. The same columns enter every subset. It returns a lower bound on B, the total number of bare edges inside A, and a witnessing subset mask. Each mask T of size t leaves d active vertices unhit. Delete a vertex cover of the surviving bare edges, of size at most B.

* At t=4 use d≤24+B. Indeed F(9)≤24 by deleting a vertex and a cover of its triangle-free link of order at most nine, of cover size at most five. Any triangle-free set left extends by the vertex, so use F(8)≤18. The link bound follows from R(3,4)≤9 at nine, R(3,3)≤6 at seven or eight, and keeping a vertex at six.
* At t=5 use d≤18+B, improved by one if d plus the number of omitted roots is at least 20. In either case a bare-free eighteen would violate the [cap-eight extension bound](../five/Caps.md) on total residual size.
* At t=6 use d≤14+max(0,B−1). With two omitted roots use also d≤13+B, improved by one if either omitted root has at most one active contact. Use the independent pairs at (7,13) in PureResidual.
* At t=7 with one omitted root use d≤11+B, improved by one if it has at most one active contact, by (6,12) and (6,11). At t=8 use d≤9+B. At a=25 use the extra seven and eight floors in Contact.

[RootMasks.csv](RootMasks.csv) relaxes distinct hits to sums of individual contact counts. The six digits in q are sorted in ascending order. For a contributor with q active contacts the ambient degree is at most min(13,17−q) by the [low-anchor caps](../Families.md). Thus maxWeight is an upper bound, with no promise of attainability. The file includes every such vector permitting weight 66 by this bound. Its pair columns assume two **additional independent pure vertices missing all six**, each with at most two active contacts. Replacing both contact counts by two only weakens the tests. Bits 0–5 refer to the ordered six and bits 6,7 to the extra pair. Each B column has a decimal mask attaining that lower bound. On a tie the largest mask wins.

| Target, conditional weight ≥74 | B | Starting vectors | After six | Also assuming the pair |
|---|---:|---:|---:|---:|
| H=42, a=25 | 0 | 953 | 788 | 442 |
| H=40, a=27 | 0 | 953 | 676 | 266 |
| H=37, a=28 | 0 | 953 | 609 | 189 |
| H=42, a=25 | 7 | 953 | 938 | 911 |
| H=40, a=27 | 11 | 953 | 949 | 944 |
| H=37, a=28 | 15 | 953 | 953 | 953 |

The bottom three B values are loose ceilings from the [ambient excess bounds](../Families.md) 30,40,46 and the respective E floors 16,18,16. At e=24 with a=25 one can take B≤3 by Contact. Always use the actual B if known. Counts refer to sorted contact vectors, not to transport rows. Neither a six of weight 74 nor its extension by this pair is assumed universal.

## Replay and remaining work

Run `bash replay.sh --lean` here with Python 3.10+, g++ with C++17 and Lean 4.33.1. Omit the flag for the integer and graph checks alone. Temporary output is compared with all five CSVs. CheckMasks.py independently tests each budget and safe-set witness. [Contact.lean](Contact.lean) checks five arithmetic implications under explicit assumptions. The graph reductions, Ramsey inputs, imported prices, finite searches and their correspondence to the host remain outside Lean.

The next gap at order 25 is to rule out the nine B≤1 contact rows at e=24 and handle B=2,3. For larger supports a proposed extension needs a shared labelled incidence matrix, with actual active endpoints, exterior adjacencies and the inherited labels. The scalar records alone cannot establish those data.
