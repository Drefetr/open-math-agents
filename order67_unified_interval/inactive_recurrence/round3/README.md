# Agent 2 · At 42 highs the induced excess is at most 22

**In a reduced noncolourable order-67 obstruction with 42 highs, E≤e≤22 and X−E≥63.** There are at most 111 induced marked edges on the 25 lows. At E=22 the checks require X≥87 and at least one internal bare edge. **The 42-high case remains open.**

## Results on the Hall input

[Counts.csv](Counts.csv) gives before and after counts. A state fixes E,D, a record fixes E,e,D, and a histogram additionally fixes aa,u,m5,m6,m7. H=42, a=25, j=1 throughout. A pair adds one attainable integer X in this projection.

| E | States before → after | Records before → after | Histograms before → after | Remaining pairs | Minimum X |
|---:|---:|---:|---:|---:|---:|
|16|45 → 43|229 → 138|71,043 → 18,118|348,759|79|
|18|42 → 40|181 → 94|35,552 → 5,347|105,243|81|
|20|39 → 35|137 → 52|15,539 → 950|19,368|83|
|22|36 → 17|95 → 17|5,611 → 39|932|87|
|24|32 → 0|58 → 0|1,479 → 0|0|—|
|26|25 → 0|26 → 0|208 → 0|0|—|
|28|1 → 0|1 → 0|1 → 0|0|—|
|Total|220 → 135|727 → 301|129,433 → 24,454|474,302|79|

[Residual.csv.gz](Residual.csv.gz) contains every remaining histogram. Bit X of the decimal integer Xmask is set exactly when that value remains. The extrema alone would fill holes in 491 rows. The tight column flags X=E+62 and is now zero throughout. To extract the next endpoint from this directory use

```bash
gzip -dc Residual.csv.gz | awk -F, 'NR==1 || $1==22'
```

## Scope and inputs

Use [MiddleAudit](../../integration/MiddleAudit.md), [TwoEnds](../../integration/TwoEnds.md) and the [order-25 transfer](../../critical_transfer/RoundTwo.md) with their stated historical dependencies. The host is K₄-free with inherited bare labels, no safe fourteen, diameter two and the reduced signing and critical hypotheses. Every witness spans A, the set of all 25 lows. Deleting any active permits a good comparison. A safe set contains no triangle or ambient bare edge. The restoration proofs use this graph structure. The diameter test also uses the saturation step. These are additional hypotheses beyond a generic Hall inequality.

Let E and e be twice the marked edge counts of the critical union and the entire induced marked graph on A, respectively, less 200. Write B=aa for the internal bare count, u for total active degree slack from thirteen, D for total active bare deficit from five, and m5,m6,m7 for numbers of highs with the indicated positive marked degrees. The marked cut has size c=D−e−u. The total cut is K=125−e−2B−u. At a high k counts its contacts into A of either kind. X sums positive excess of bare degrees over nine. In particular E and e need not coincide.

The numerical baseline is 35a58112 plus [hall at 96fccb6](../../hall/Agent2.md). [ReplayFrontier](../../hall/ReplayFrontier.py) confirms the three original digests, 6,551 states, 39,502 records and the 119 origins, 187 successor states and 135,929 paired rows of that baseline. The concurrent [contact recurrence at 48cb507](../../pure_neighbourhoods/round3/Contact.md) independently gave e≤24. The subsequent [integration v1 at dd46d39](../../integration/round3/README.md) still has the same 220 states and 727 records at 42 highs. We reapply its order-25 Hall and crossing prices on individual histograms. Its original-route counts have a separate scope. We make no changes to those routes or to other agents' catalogues.

## Proof and verification map

1. [TopExchange](TopExchange.md) tests all [20 restoration histograms](TopExchange.csv) at e=28 by simultaneous insertions. [PureSlack](PureSlack.md) retains slack and internal bare edges. [Triple42](Triple42.md) proves the mixed extension. [Pure42](Pure42.md) eliminates the seven X−E=62 keys separately. [Mixed42](Mixed42.md) gives a root comparison covering arbitrary mixed populations and a second proof against e≥26 at B=0. The one-edge case at e=26 fails the pure or mixed price even with strict surplus. The imported t=607 row excludes B≥2 there.
2. [Restore67](Restore67.md), [Bare7](Bare7.md), [Restore8](Restore8.md) and [RestoreExtra](RestoreExtra.md) establish stronger safe-set floors. [Recurrence](Recurrence.md) feeds them into the independent-prefix test. At B=2 three populations at K=97 remain before checking an actual exterior neighbourhood. Each fails diameter two. Together with the imported price at B=3 this proves e≤22 independently of the X projection. [Independent.py](Independent.py) repeats the decisive recurrence in Python.
3. [Fibre42.py](Fibre42.py) specialises [Fibre.cpp](../../integration/Fibre.cpp). The packed data are the relevant rows of five round-two layers, with family indices renumbered. The script removes mixed-count dominance, visits each allowed B independently, tests every eligible X including parity and uses the least allowed rich count at each candidate since all further prices are nondecreasing in it. Other witnesses need only exist for each key and X. The later Terminal partner condition requires a≥27 and E≥38. The union of X minima, maxima and near masks is checked against all 727 historical keys. This gives 2,332,391 initial histogram and X pairs.
4. [Residual.py](Residual.py) intersects the actual masks with the new tests. The [integer prices](Mixed42.md) also use the recurrence populations, allowing separate minimisers as stated there. The published residual is exact for these specified necessary conditions. No adjacency matrix, compatible choice of every link or jointly attained extremiser is asserted.

## Replay

Use an LF checkout, Python 3.10+ with assertions enabled, Bash, gzip and g++ with C++17 and signed 128-bit integers. From this directory run

```bash
bash replay.sh
lean Pure42.lean
lean Cut42.lean
```

The shell replay checks the historical input digests, compiles the finite verifiers, compares their outputs, regenerates all histograms and compares the uncompressed catalogue and counts. It requires no solver. For an additional comparison with materialised [round-two layers](../../integration/RoundTwo.sh), use `bash replay.sh --layers /path/to/layers` where the directory contains the files named in Layer.sha256. This verifies all five used digests and reconstructs the packed input. The two Lean 4.33.1 files prove aggregate arithmetic under explicit hypotheses. The graph arguments, numerical correspondences and finite enumerations remain outside Lean.

## Exact gap

At E=22 the 39 rows split by B=1,2,3 as 1,23,15. At the new minimum X=87 only e=D=22, u=0, m5=m6=m7=0 and B=1 or 2 remain. The first choice forces K=101, the second K=99. A proof must also handle larger X and the lower E layers. There are twelve rows with X−E=63 across E=16,18,20. A useful next test is to realise the light vertices' actual neighbourhoods simultaneously and to enforce common active endpoints in the independent-prefix tests. This is a proposed refinement. No conjecture is used to remove rows.

## Concurrent result

[Critical transfer at cd64c05](../../critical_transfer/round3/Interface.md) independently obtains the 111-edge ceiling for a broader class of 25-sets. Its ceiling alone leaves 162 states and 400 records on the H=42 Hall slice. The recurrence proof here uses the reduced host and gives the same ceiling. The finer prices and histogram tests here remove a further 27 states and 99 records relative to that ceiling on the stated baseline. These removals overlap other agents' results. Intersect by keys when updating the joint catalogue.
