# A common target for both endpoints

In either of these situations the integrated necessary conditions imply

    2(X−E) ≥ 124 + 7r.

* The reduced noncolourable host has H=42.
* The original noncolourable host has 33 highs and the variables are measured **after** the minimum-positive signing and completion, or after reversing that same signing and completing.

Here E counts critical excess, r counts inactive lows and X belongs to the specified completed host. No inequality on X₀ follows by reversing monotonicity. In particular the second assertion is about the two choices coupled in [Transport](Transport.md).

## Projection proof and sharpness

[TwoEnds.py](TwoEnds.py) checks the following minima on the regenerated tables. At H=42 the excesses 16,18,…,28 have X floors 79,81,83,85,87,88,91. Hence X−E≥62 with r=0. Equality forces E=26 and either e=26 with 26≤D≤29 or e=D=28. The minimum for a record bounds every assignment within it, including those with a different mixed population.

At original H=33 use [Transport.csv.gz](Transport.csv.gz) with the shared exterior support. For **each** orientation the minimum of the stored X lower bound minus E at r=0,1,2 is 62,66,69 respectively. These give the claimed inequality by integrality. At H=34 every route now has r equal to the exterior support size, so all highs are pure and X≥86. For equality in the displayed inequality the projection allows just the following possibilities.

| H | a | E | D | r | Mixed highs | X |
|---:|---:|---:|---:|---:|---:|---:|
|40|27|18|18–21|0|0|80|
|37|28|16|25|2|0|85|

The intercept 124 is largest for slope 7 in this doubled objective. With that intercept the slope is largest too, by r=2. These statements concern the recorded bounds. No equality graph or simultaneous assignment attaining these minima is claimed.

For signs + and − let s=r₊+r₋. Minimise the **sum of both stored bounds on each common tuple** minus 2E. The two odd values of s give stronger bounds than adding unrestricted one-side minima.

| s | Tuples | Lower bound on X₊+X₋−2E | Sufficient upper bound to exclude |
|---:|---:|---:|---:|
|0|160,656|124|123|
|1|10,070|130|129|
|2|5,085|132|131|
|3|8|136|135|
|4|4|138|137|

Thus a sufficient common target is **2(X−E)<124+7r** for H=42 and at least one of the two successors of each 33-high origin. The sum caps give a second way to exclude the latter without choosing the cheaper sign. All such upper bounds remain open.

## Checking the new origin restriction

The [normalisation](../simultaneous_selection/transition/Normal.md) at d8160cd7b59efa1a783faa8129caca6419976194 changes a third host. At a high with bipartite marked link and at most one marked low neighbour, orient its bipartition so any low spoke is negative. Every link edge has a positive high spoke and a negative spoke. On deleting the negatives, every destroyed triangle therefore leaves a bare high-high edge. Newly bare chords may be discarded since each such triangle already has its surviving spoke. No old bare edge is touched. No low-low chord is changed, and the new marked edges are a subset of the old marked edges. This preserves the bare degrees on lows and every individual critical witness, all of whose vertices are low. Each move decreases the number of marked edges. Completing among highs creates no triangle. Only the unchanged triple (a,e₀,D₀) is joined to the original table.

A triangle-free link with an independent set of size h−2 or larger is bipartite. Indeed any odd cycle would have length at least five and need at least three vertices in every vertex cover. This justifies the additional two-low-neighbour restriction for those positive high columns. At a=33 there is space for at most one inactive marked neighbour. The remaining pure-root, comparison and interpolation rules are those of Normal and [Layer](../simultaneous_selection/transition/Layer.md).

[NormalAudit.py](NormalAudit.py) uses the specialist's column generator. It recomputes starter charges, price signs, family allowances and cut maxima independently of the specialist price evaluator. All 24 affected triples have D₀−e₀ between 0 and 7 and width cap at most 1374. At U=1378, each of the four alternatives uses 28,636 columns. The largest of the [96 corrected numerators](NormalAudit.csv) at scale 10⁸ is −94,467,931,892. Thus all 24 triples disappear, leaving 141. The full [driver](Complete.sh) also calls Normal.py on the other orders. See [Terminal](Terminal.md) for the commands and source manifests.

In Erdos151.Order67.Integration.TwoEnds the [Lean file](TwoEnds.lean) proves floor, paired and spoke with axiom sets contained in propext, Classical.choice and Quot.sound. The assumptions to floor come from the finite replay. The graph-to-column correspondence, existence of the signings, historical inputs and the numerical minima are outside these Lean statements.
