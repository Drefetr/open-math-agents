# Original H₀ = 33 · round three

**27 original triples are excluded.** In the noncolourable branch
the remaining original support satisfies 26≤a≤31, 16≤E≤e₀≤20 and
X₀≥41. At a=31 the only possibilities have E=e₀=18 and 18≤D₀≤23.
Both completed successors have 35≤H≤41. The original H₀=33 case
remains open.

These are computer-assisted necessary conditions under the historical
order-67 hypotheses. The input is [Original5](../transition/Original5.csv)
at 35a58112dc83945441280707cd9e1dd2ca34ee56 with the [Hall
baseline](../../hall/README.md) at 96fccb65b0118e95225eca70b66634459e887db0.
The original six numerical inputs are unchanged. Two additional inputs
come from [integration v1](../../integration/round3/README.md) at
dd46d39cb86b97752d6ef05207765e69e42551b4. All eight are pinned in
[Inputs.sha256](Inputs.sha256).
Use the 119 open IDs, including their admissible c₀ values. The 141-ID
snapshot predates Two and Pages.

| Projection | Hall replay | After checking c₀ | Here |
|---|---:|---:|---:|
| Original (a,e₀,D₀) |119|119|92|
| Minimum-positive completed (H,a,E,D) |187|187|136|
| Paired transport rows |135,929|135,629|53,860|

## Which parents close

| IDs from Open33 | Original parameters | Argument |
|---|---|---|
|424–425|a=32, e₀=18, D₀=22,23|[Boards](Boards.md) and [Pair](Pair.md)|
|403–407|a=31, e₀=22|[Three](Three.md)|
|394–401|a=31, e₀=20|[Three](Three.md) and [Simultaneous](Simultaneous.md)|
|389–390|a=31, e₀=18, D₀=24,25|[Three](Three.md) and [Cycle](Cycle.md)|
|369–378|a=31, e₀=16|[Stars](Stars.md)|

The pair reduction handles all original cuts four and five in the
two-inactive case. Its worst corrected numerator is −124467733895.
The three-inactive reduction tests all starter alternatives and both
types of inactive graph. Its worst numerator is −4316451535. Both
use scale 10⁸. These tests exclude their entire original triples.
Independently, matching colourings at opposite ends of a critical
edge excludes a single order-31 witness of excess 16. Its scaled
slack would be at least 773321 with budget 512000. This also removes
routes with a=31 and E=16 at larger e₀. Its separate effect on the
reduced Hall baseline is 65 states in three groups and 366 records.
Intersect the actual keys before combining with other specialist work.

| a | Surviving e₀=16 | e₀=18 | e₀=20 |
|---:|---:|---:|---:|
|26|9|3|0|
|27|9|4|0|
|28|10|5|0|
|29|10|8|2|
|30|10|8|8|
|31|0|6|0|

## Paired signs and surplus

First take the [TwoEnds](../../integration/TwoEnds.md) equality rows
on the full baseline. [Zero](Zero.md) excludes equality in each
orientation. At H=40 the 85 rows have X≥81,82,83,84 at D=18,19,20,21
respectively. [Edits](Edits.md) excludes 21 of those rows outright.
The other 64 remain possible with surplus. The sole H=37 row
(transport 13443, ID 229) needs X≥88 on each side and **sum at
least 178**. It too remains open.

On the full projection the first disjoint rejection counts are
300 by Pages, 165 by Pair, 43,796 by Three, 9,664 by Stars and
28,144 by the minimum-sign tests. The latter comprise 200 shared
negatives, 4,062 positive chords, 512 negative chords, 14,530
splits, 8,490 board bounds and 350 star bounds. In total 82,069
rows are excluded. Single-test counts in the component notes overlap.

[Joint](Joint.md) uses one original exterior degree and edit profile
at each vertex in both signs, then prices the **sum** prior to
projection. It improves the sum over the two separate new minima
on 50,664 surviving rows, by up to 18. The Hall test removes 108
original bare-count options. The v1 marginal intersection removes a
further 17,712 original bare-count options, leaving 896,498, and
allows 687,365 original deficit options. These refinements do not empty an additional
row. The one-side floors for X−E at r=0,1,2 are 63,67,72.
Here s=r₊+r₋ with r=67−a−H evaluated after the respective completions.

| s | Residual rows | Old floor for X₊+X₋−2E | New floor | Sufficient upper cap to exclude |
|---:|---:|---:|---:|---:|
|0|45,509|124|126|125|
|1|5,536|130|133|132|
|2|2,806|132|136|135|
|3|6|136|142|141|
|4|3|138|146|145|

Thus X₊+X₋≥2E+126+5s, with extra savings at s=1,3. These
are lower bounds on the two **completed** X values. The last column
gives targets for further work. No such upper bounds are assumed.

## Machine-readable output

* [Parents.csv](Parents.csv) counts each reason and all open rows per
  original ID, including X0_min from Original5. A parent closes exactly
  when open is zero. [Successors.csv](Successors.csv) gives the
  minimum-positive projection and a bitset indexed by original ID.
* [Eliminated.csv.gz](Eliminated.csv.gz) and
  [Survivors.csv.gz](Survivors.csv.gz) partition the input by transport,
  the **one-based data-row number** of [Transport.csv.gz](../../integration/Transport.csv.gz)
  before filtering. The source id is the **zero-based** row index of
  [Open33.csv](../Open33.csv). Both outputs retain the full pair of
  state keys. E is the critical union excess, e the common retained
  induced excess, c the retained marked cut and n its exterior support.
  The original data are e0, D0 and c0. plusAA and plusAO count positive
  edits meeting A. signedD and reverseSignedD precede completion.
  Unprefixed H and D and reverseH and reverseD are completed data.
* [Tight.csv](Tight.csv) records all 86 old double equalities. newX
  and newReverseX are individual Zero floors before the sum check.
  A surplus entry points to the surviving paired row.
* For an open row choose an entry of [Supports.csv.gz](Supports.csv.gz)
  at its supportID. oldMask, plusMask and minusMask indicate inactive
  positions on the same ordered mixed support, with degree five first
  when n=2. t0 is the original inactive deficit. plusDefects and
  minusDefects encode the possible final deficits for that entry.
  prePlus and preMinus in the route file are the input Pre masks.
  Bit k denotes value k in each numerical mask. z0mask lists common
  original internal bare counts, with the least used in the sum bound.
* Choose X values from Xmask and reverseXmask **also satisfying**
  X₊+X₋≥XsumFloor for the chosen support entry and
  sumLo≤X₊+X₋≤sumHi. Xlo, reverseXlo and
  sumLo are the three projected minima over all entries for that row.
  They need not occur together. Hexadecimal masks use the 0x prefix.

[Routes.py](Routes.py) matches all 135,629 v1 sign records on all
18 source fields. It uses the original z and t masks and all six
individual and sum bounds from Signs, intersecting the individual
X masks with the union of Points at the same (H,a,E,D,e,c,n).
It never fills the holes between extreme values. As in the v1
output the z and t masks are marginal. To impose the full conditional
v1 search, retain the fixed (z,t₀) alternatives in Signs.py before
projection. No claim of joint attainment is made here.

## Reproduction and scope

From this directory with Python 3.10+, g++ and Lean 4.33.1 on PATH run

    sh Replay.sh

The script runs the unmodified Hall replay, regenerates the finite
comparisons using integer arithmetic and saved prices, checks the
CSV contents, audits the partition independently and runs three Lean
files. To regenerate local outputs intentionally use
`python3 -B Three.py --write` then `python3 -B Routes.py --write`.
The CSV checks compare decompressed text with LF normalisation.
No numerical optimizer is required.

Imported results include [RoundTwo](../transition/RoundTwo.md),
[Pages](../transition/Pages.md), [Transport](../../integration/Transport.md),
the project comparison bounds, link catalogues, private-group bounds
and the two small-cap checks cited in Zero. Their full historical
dependency trees are outside this replay. The new graph arguments are
in the component notes. [Zero.lean](Zero.lean), [Stars.lean](Stars.lean)
and [Joint.lean](Joint.lean) check arithmetic implications, including
the star price summation. Neither the graph-to-profile implications
nor the enumeration are formalised here.

**Remaining gap.** Every one of the 92 original parents has a zero
retained cut route. These account for 42,741 rows. An argument covering
only positive marked cuts cannot close any of these parents in this
projection. The shared masks are necessary data. Full incidence
realisability with one marked graph and compatible completions remains
open. No conjecture enters the exclusions.
