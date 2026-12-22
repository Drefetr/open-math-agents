# Pricing the surplus of the same three selections at all deletions

Assume the original, noncolourable H₀ = 33 branch with all inputs of
[Layer](../transition/Layer.md) and [Normal](../transition/Normal.md).
The 78 open parents in [Parents.csv](../round3/Parents.csv) with
26 ≤ a ≤ 30 and D₀−e₀ ≤ 7 are impossible. This covers 40, 28 and 10 IDs
at e₀ = 16, 18 and 20. In [Paired3](../../integration/round3/v3/Paired3.csv.gz)
they account for 37,414 transports, including 32,510 with c = 0.

As in Normal, first normalize and complete only among existing highs.
The marked graph shrinks, all active witnesses persist and low bare
degrees are unchanged. H₀, a, E, e₀ and D₀ persist, and we use no
identification of the resulting exterior with either completed sign.
On this one host use Normal's grouped Layer model at W ≤ 1380, checking
the individual caps in [Layer.csv](../transition/Layer.csv). Every
active deletion admits a good colouring by the imported spanning
argument of [Restart](../transition/Restart.md). The number m of marked
crossings satisfies m + Σ_{x in A}(13−d_x) = D₀−e₀ ≤ 7.

## A triple with a controlled number of copies

At a vertex write b,h for its bare and marked degrees, r,j for the
corresponding degrees into A, and q = h−j. For each high use

    Q(q) = (0,0,0,0,2,2,3,4)[q],    k = a−24.

Seed all 34−a inactive lows and k highs with largest Q. These ten
vertices admit a covering triple of surplus zero by
[Lower32](../../../order67_lower33/Order67Lower32/Order67Lower32.md).
Insert remaining highs in uniformly random order. With at most six
earlier neighbours, use the covering extension of Lower32. With seven,
use the separate extension without required spoke coverage. No later
neighbour then exists, so those omitted spokes are never link edges at
another insertion. In particular all marked exterior chords of mixed
triangles are covered. A high meeting a crossing has q ≤ 6.

An unseeded high with q ≤ 6 incurs surplus at most Q(q). For q = 7
use [Early25](../transition/Early25.md). When every neighbour is in
the starter its four-colour triple costs at most eleven spoke copies
by [Inactive](../../../order67_lower33/Inactive.md). Otherwise the number
of earlier neighbours is uniform on a final interval ending at seven
and containing six. The bounds there are three and five surplus units,
and all earlier bounds are at most two. Hence some order achieves total
surplus at most the sum of Q over the unseeded highs. We fix such a
triple, independently of any other comparison.

Take λ to be the (k+1)-st largest Q among the 33 highs. The top-k
sum is kλ + Σ max(Q−λ,0). Hence this λ also gives an exact deduction
in Layer's unchanged threshold calculation. Its additional row `q4`
requires at most k positive values at λ = 0, or at least k+1 values
at least λ for λ > 0. The two cases include every tie.

For exterior vertex v let t_i(v) count its selected exterior incidences
in selection i. The total of Σ_i t_i(v)−q(v) over exterior vertices is
twice the surplus. We therefore have

    Σ_{v exterior} (Σ_i t_i(v) − q(v)) ≤ 2 Σ_high min(λ,Q) − 2 kλ.    (1)

When λ = 0 every unseeded high has q ≤ 3. Coverage with no surplus
forces each exterior marked edge to occur once, so Σ_i t_i(v) = q(v)
separately at each exterior vertex.

## Comparisons with fixed multiplicities

Use [CrossCoverage](../../../order67_lower33/CrossCoverage.md), including
its finite assertion for at most seven marked crossings. For each
selection form a pair of comparisons after each active deletion.
Use the same exterior selection in both comparisons, all surviving
bare edges, and complementary active colours from a good colouring.
Every triangle must have one or two chosen edges in each comparison.
The graphs are then triangle-free with independence number at most
thirteen, since independent sets are safe in the original host.

In the bipartite type O case each crossing gets multiplicity one.
Otherwise five crossings at one active x form a chordless five-cycle
in its link. As in [Cycle](../round3/Cycle.md), x has b = r = 0,
h = 13, j = 8 and link independence number at most six. The eight
internal neighbours contain the critical eight-link of independence
number at most four by the imported Upper32 input of Cycle. Its
five exterior neighbours add at most two. Besides x each active has
at most two marked crossings, every active has degree deficit at most
two, each exterior vertex has j ≤ 3, and at least five exterior
vertices have j ≥ 1 and q ≥ 2. These are the case filters in the code.

Use the fixed cycle choices of CrossCoverage, the same in both members
of each pair. Their three counts are at most three apiece and sum to at
most seven by coverage of the five chords. The at most **two** extra
crossings get complementary bits by CrossCoverage, even under restriction
and a new choice of active bits. Thus all multiplicities are restrictions
of fixed weights before deletion. At x, i selected spokes mean i double
and eight single incidences. At an exterior cycle end with spoke bit l
and selected exterior degree t the double and single counts are
b+t+l and j−1, with r+l and j−1 into A. At ordinary vertices these
counts are as in [Simultaneous](../round3/Simultaneous.md).

Apply the two summed singleton inequalities of [Pair](../round3/Pair.md)
with these counts. As in Cycle, the positive-weight neighbourhood of a
double-only vertex is independent in the positive support. A triangle
with two double edges and a positive third would survive in one comparison
after an active deletion outside it. On A we have 18−w ≥ j−8 with w
the weighted degree, including at x where w ≤ 14. Internal marked edges
all have weight one. Thus the payment for a double-only root with
r′ > 0 double active contacts includes e₀ + 8r′ ≥ 16 + 8r′.
Only originally pure vertices get the extra reverse contact payment.
At a cycle end the call to `effective` uses h−1 ≥ 2, so it also cancels
that payment whenever required. No independence assumption on a mixed
neighbourhood is used.

## From (1) to integer prices

For each of the two singleton inequalities, sum its local coefficients
over the three selections. This total is nonnegative. Add p times the
nonnegative slack of (1), for the four row and p choices of
[Surplus.py](Surplus.py). The resulting condition is still necessary.
At an exterior vertex maximize each coefficient minus p t over all
0 ≤ t ≤ q. For λ > 0 take this maximum three times, then add p q
and at a high add 2p min(λ,Q). For λ = 0 instead maximize the sum over
sorted triples with sum q. Symmetry of the expression permits sorting.
Every eligible exterior vertex may use either the ordinary or cycle-end
formula in each copy. In the cycle case maximize separately over the
possible sorted triples of spoke counts at x. The cut contributes −2p kλ.
These are upper relaxations of the required local terms. No simultaneous
realization of their maximizing profiles is assumed.

To use one matrix over several orders, subtract `shift(a,f,i)` locally
before taking the maximum over orders. Here f indicates activity and i
is the row index. Add back a times the active shift and 67−a times the
other shift on that cut. This preserves each actual sum. The shifts
are arbitrary integers chosen for sharper grouped bounds. The added
vertex coefficients are independent of the marked count into the
inactive lows, so the existing affine endpoint reduction remains valid.

## Exact replay

From `order67_unified_interval` run with g++ and assertions enabled.

```sh
python3 -B simultaneous_selection/round5/Surplus.py
```

The price vectors in [Surplus.json](Surplus.json) are checked by the
integer [Residual.compute](../upper/Residual.py) procedure described in
[Order31](Order31.md), using the same input revision and dependency
hashes. Each output entry is a corrected upper numerator at scale 10⁸
and must be strictly negative. Cycle columns are blank when D₀−e₀ < 5.
The new deduction is computer-assisted and outside Lean. It depends on
the cited historical arguments and finite checks. Solver feasibility
judgements do not enter verification.

Join [Surplus.csv](Surplus.csv) by `(id,a,e0,D0)` against
[Original5](../transition/Original5.csv). Each excluded parent removes
all its transports, every pair of masks and all successor refinements.
No other ID is affected by the same successor appearing here.
