# Deletion lengths and the concurrent results

This supplements the [original 33-high proof](README.md) at
`d2213e117e1298cd1cc52160a3097e5f490f2f05`. The 92 parent exclusions
remain independent of all imports here. These additional deductions are
computer-assisted, subject to the same historical inputs and outside Lean.

## Greedy

Use a completed reduced record in the [reconciliation](../../integration/round5/README.md)
with 34 ≤ H ≤ 41. Follow the actual greedy run of length j defined in
[Proof](../../integration/Proof.md) and [JointProof](../../integration/JointProof.md).
At every stage recompute the union of minimal witnesses in the inherited
marked graph, and call its support size b. Each surviving witness was
already a witness before deletion. In particular every one is still
embedded in the initial host. Thus 25 ≤ b ≤ 33 while the union is
nonempty. This observation is important because the remainder need
not itself be a reduced host.

Let g(b,j) be a lower bound on the current union excess when j deletions
are still needed. Set g(b,1) to 20 for b = 29,30,31 and 18 otherwise.
Indeed every single witness costs at least 18 by the order-25 floor,
[PathRank](PathRank.md) at 26–31, and strict density at 32–33, as
detailed in the main proof. A spanning one costs at least 20 in the
three indicated cases. If a witness omits s > 0 current active vertices,
its excess on its own support is smaller than the current union excess
by at least

    d(s) = 8s − 2 floor(s²/3) ≥ 8      (1 ≤ s ≤ 8).

To see this, each omitted position has union degree at least eight.
The number of union edges lost is at least 8s less the number internal
to the omitted set. Turán bounds that internal count by floor(s²/3).
Subtracting the new excess from the old subtracts 8s from twice the
edge loss. This proves the same drop for passage to **any** subgraph
on the surviving positions.

For j ≥ 2 apply the bound to all currently active positions lost
in the first deletion, including positions that cease to be active
without being deleted. At least the chosen active vertex is lost. The
remaining run takes j−1 steps. Hence use

    g(b,j) = min { d(s) + g(b−s,j−1) : 1 ≤ s ≤ b−25 }.

The minimum of an empty set is infinity. The replay cross-checks these
minima by enumerating all strictly decreasing support sequences and
counting edges in the balanced tripartite graph on each lost set. This induction only requires
that at each step an active vertex is deleted and the run stops at
colourability. It uses neither the width of a chosen vertex nor the
reduced degree assumptions on a remainder. For example g(31,3) = 36.
The earlier lower bound 16+8(j−1) would only give 32.

Reject a key (H,a,E,D,e,j) for E < g(a,j), including an infinite bound.
This excludes 3,707 **additional** records beyond the 6,134 initial
cuts. The [independent table](GreedyCuts.csv) includes both sets,
with the initial certificate retained in every overlap. It removes
9,841 records and 130,282 record/X choices. There are no additional
cuts at H = 34 or on the paired transports, where j = 1.

## Greedy26

Optionally import the individual 114-edge floor and extra vertex lemma
of [order 26](../../critical_transfer/round5/README.md), revision
`9a2465aff04ac32228340ddceea796bad216accf`. Set g(26,1) to 20 and
g(26,j) to infinity for j > 1. This holds even at intermediate
stages. If there were a 25-witness among 26 active positions, its
vertices would give a set C of marked minimum degree eight with at
least 109 marked edges in the initial host. The other position would
be a low with at least eight neighbours in C by its current union
degree. This contradicts the [extra vertex lemma](../../critical_transfer/round5/Overlap.md)
in the initial host. Thus all witnesses on this support span, and one
deletion suffices. Recompute the entire recurrence with this change.
For example g(27,2) increases from 26 to 28 and g(27,3) becomes infinite.

[Greedy26.csv](Greedy26.csv) contains only the 2,709 further record
cuts relative to GreedyCuts. It overlaps external tables. Exactly 833
records and 9,848 choices fall beyond the intersection of the independent
and three external streams. Both Greedy files are partial record-domain
inputs for [Intake](../../integration/round5/Intake.py). Match all six
fields, require input_Xmask equal to the reconciled retained mask and
intersect retained_Xmask across sources. Bit X encodes X. Keep every
omitted key. Neither file contains H = 42.

In the **original** H₀ = 34 host only the support theorem at 26 is
needed for the extra transfer here. Remove all bits of retainedD0 for
a = 26 and e₀ < 20 in [Parents34.csv](Parents34.csv). This removes
exactly (26,18,D₀) for D₀ = 18 through 45. The other 1,560 triples
remain as necessary conditions. No reduced X bound is transported
backwards.

## Concurrent comparison

[Concurrent.py](Concurrent.py) pins all table bytes by SHA-256.
Besides order 26, the optional imports are the
[one-inactive intake](../../hall/edge110/round5/one_inactive/README.md)
with replay at `97b94a3cf721b8a4204490accd63d79a10685511` and
[shared contacts](../../active_contacts/round5/README.md) at
`72c35a329a102fbc4c3d698abd3c0019fcaa25df`. The one-inactive file
has the same intake hash as in the earlier overlap check.

| Reconciled stage | Records | Record/X choices | H = 34 records | H = 34 choices |
|---|---:|---:|---:|---:|
| Baseline | 34,689 | 422,877 | 739 | 3,448 |
| Independent, including Greedy | 24,848 | 292,595 | 398 | 1,984 |
| Three external streams alone | 28,809 | 326,984 | 555 | 2,551 |
| Intersection | 21,287 | 237,934 | 322 | 1,516 |
| With Greedy26 | 20,454 | 228,086 | 322 | 1,516 |

[ConcurrentRecords.csv](ConcurrentRecords.csv) also gives state and group
counts, the lowest X and the full mask of the lexicographically first
record at each stage. Totals include the unchanged H = 42 input.
At X ≤ 80 exactly one record remains, (37,27,30,43,30,2) with X = 80.
No existence result follows.

For the signed comparison the order-25 rule is disjoint. Apply the
order-26 Records file as a whole-key test on **each** completed side,
using the historical six fields, ignoring its extrema and near mask.
Exactly the 3,140 routes at a = 26 fail. For contacts, the outer
comparison uses the rebuilt LiveSigned changes on the same transport
and ID, with both signed masks and the exact sum mask. The joint
comparison starts from [Relations.csv.gz](Relations.csv.gz) by
jointRelation in [Pairs5.csv.gz](Pairs5.csv.gz). For every forward
X allowed by the external key take the intersection of its partner
row and the reverse key's external mask. The checker also tests
containment of each pair in the signed rebuild, including its sum.
This works because the external record rules depend only on the
completed keys and X. Intersection thus commutes with projection of
the common support and deficit variables. No alignment is chosen
afresh. Whole-parent proofs remain in force.

| Stage | All routes / IDs | Zero cut / IDs | Positive cut / IDs | Ordered pairs |
|---|---:|---:|---:|---:|
| External outer | 50,720 / 80 | 40,298 / 80 | 10,422 / 29 | 50,115,054 |
| External joint | 50,720 / 80 | 40,298 / 80 | 10,422 / 29 | 44,020,150 |
| Then board, Order31 and Surplus | 14,303 / 7 | 8,589 / 7 | 5,714 / 7 | 13,950,951 |
| Then PathRank | 0 / 0 | 0 / 0 | 0 / 0 | 0 |

[ConcurrentPairs.csv](ConcurrentPairs.csv) lists all surviving original
IDs by stage. The final per-transport table remains Pairs5, with
empty relation on every route. This comparison concerns only the
specified revisions. The initial result remains reproducible without
accepting any of the three optional imports.

## Replay

From order67_unified_interval, with the dependencies of the main replay
and Python 3.11+, run the following after Replay.sh.

```sh
python3 -B simultaneous_selection/round5/Greedy.py
python3 -B simultaneous_selection/round5/Concurrent.py
```

The optional imported checks have their own proof dependencies. Their
commands from the same directory are

```sh
python3 -B hall/edge110/round5/one_inactive/Verify.py
bash critical_transfer/round5/replay.sh
python3 -B active_contacts/round5/Single.py
python3 -B active_contacts/round5/Check.py
```
