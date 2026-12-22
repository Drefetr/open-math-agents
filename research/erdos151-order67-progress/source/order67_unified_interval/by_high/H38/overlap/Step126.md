# Individual order-28 witnesses require at least 127 edges

Assume the reduced H=38 host hypotheses in [Floor28](../Floor28.md).
Take any edge-minimal noncolourable witness Q of order 28 on the
inherited marked edges. This result concerns M=e(Q) independently
of the union size, degree slack or placement of exterior edges.
It is a computer-assisted result outside Lean.

## Inputs and the first step

[Raise28](../Raise28.md) gives M≥125. The [H39 order-28 argument at 125](../../H39/Step125.md)
at revision 3a7ec8314653d19416fa0a346e5db3e3e39d2e8f applies verbatim after checking the exterior.
Every vertex of Q is low. Its 39-vertex exterior contains 38 highs and
one low and hence admits a good colouring of the inherited markings,
since a minimal obstruction would need at least nine low vertices.
The exterior caps in [Span](../../H39/Span.md) use only this colouring,
the exterior size and the common-neighbour refinement at twelve.
Thus they remain valid here including the refined cap at eleven.
The stars and losses there are all inside Q. For strict triangle rank
one can use the argument below also at 125. This gives M≥126.

For M=126 the ordinary thirteen-link bound still forces all positions
light and its full closure loses at least 78 edges as in Floor28.
Write w=d−8 and T for the triangle count in Q. The rank argument in
Raise28 under equality T=M now gives

    3(140−M)+5u ≤ m+G+min(G,10u),    m+G ≤ 2M−224−2u.

For M≤126 the left side is at least 42+5u. The right side is at
most 28 for u=0, 36 for u=1 and 56−4u for u≥2. Hence T≥127 at 126.

## Prescription bounds

For a failed blue prescription on a triangle-free X in a K₄-free F
of order at most 23 with |X|≤13 we have

    e(F) ≥ 63+max(4,e(F[X])).

Indeed use [Boundary63](../../H39/Boundary63.md). To get the constant 67,
move any outside position seeing an independent subset of X into X,
preserving failure. The ten-position extension forbids reaching ten
outside positions and ensures the size limit 13 throughout. When all
remaining outside positions see edges of X, assign each one such edge
as a label. Equal labels form independent classes. If X now spans at
most three edges, X is bipartite and the two parts plus these classes
give a proper five-colouring. Pull back a blue five-cycle through the
pair used on X and the red complementary cycle. This contradiction
proves the extra bound by applying Boundary63 to the enlarged set.

Use the [two-start test](../../H39/Step125.md) with this stronger bound.
At a centre x let H be its link, g(v) the neighbours of v inside H
and X_v its neighbours outside H and x. Fix for each start v the
induced minimal failure with prescription on X_v. The rules forcing
x and z⊆H missing, including tentative losses and compulsory survival,
are unchanged. For F=Q−x−z require at least 67 edges. When |z|≤3
this holds automatically since at most 12+33 edges are lost. When
|z|≥4 also apply the 63 plus prescribed edge bound on the enlargement
X_v ∪ (g(v) minus z), with the same 2, 6 and 10 lower bounds and
additional contacts as in Step125. Keep the eleven-outside test.
The all-light, one-heavy and two-heavy arguments in Floor28 and Raise28
continue to apply at d≥10 because e(R)≤126−6d<67 rules out full closure.
Thus at least two positions are heavy and when exactly two are heavy
both are large (degree at least ten).

## A common remainder with retained positions

At a small centre of degree d=8 or 9 take any actual forced closure
z before tentative extra losses, with |z|≥4. For every start in z
whose forced closure includes z, the same F fails the original
prescription on X_v. Call these starts C and write c=|C|. They need
not retain the same subset of H. Put B₀=e(F)−67 and suppose 0≤B₀≤2.

Every position in H minus z has degree at least eight in F by closure.
Every other vertex has positive degree there, since if it had none its
Q-neighbourhood would be contained in H and it could copy the spokes
of x. Each vertex of F-degree at most three can be deleted for every
start by the prescribed restoration in Floor28. All such vertices
together therefore lose at most B₀ edges. Two adjacent ones would
have combined F-degrees at most three. For Q-degrees p≤q they
share at least p+q−3−|z| neighbours in z, since both miss x.
This exceeds p−4 for q≥9. For p=q=8 it gives at least four,
impossible at an eight-eight edge by the two-star test. The vertices
to delete are independent, so their number k is at most B₀.
Delete them for all starts. The remaining deficit is at least the original deficit minus
6k since their combined edge loss is at least k.

Every vertex now of degree below eight must be prescribed in every
start. Indeed no additional removal losing three or more edges can
fit. No vertex originally of degree at least four can have fallen
to a removable degree of at most three, since deleting it as well
would lose at least its original degree. For a vertex of degree four
to resist removal its link must be a path on four positions with
both endpoints prescribed, as in Floor28. If C contains an edge, its
two ends cannot both see this vertex and a fixed endpoint of the path.
Thus take r=5 when C spans an edge and r=4 otherwise.

Every remaining deficient vertex has degree at least r and sees all
c starts. Its Q-degree is at least r+c and at most twelve. Its number
is therefore bounded by zero when r+c>12, and in any case by the
minimum of |X_v| over C. At each v deduct w(x) and the weights of
g(v) from the exterior cap for the neighbour weight sum at v. Every
remaining deficient vertex uses at least r+c−8 of this allowance,
since it is in X_v. When this is positive it gives another upper bound.
Let K be the minimum of all these bounds. Necessarily

    8|F|−2e(F)−6B₀ ≤ K(8−r).

## Certificate

[Step126Small.cpp](Step126Small.cpp) applies these tests to the same
8/9 seeds as Step125, trying all assignments up to neighbour weight
17. [Step126Large.cpp](Step126Large.cpp) uses its 10–12 catalogue,
the two-heavy restriction above and [Step124](../../H39/Step124.md)
with 59 as the loss budget. A demanded incidence is one where the
opposite vertex must survive a start. Supply is as in Step125.
Additionally record a demand of the stronger kind if that survival is
required despite all common positions being in z. In the reverse link
the loss of the small endpoint and every common position must then
leave a strong graph. The large checker counts this supply separately.

Use [Step126Price.txt](Step126Price.txt), zero on absent keys.
Start at A−Bw+C(2t−3d), t the link edge count. The first three
negative indices give A=993871, B=1000000 and C=34091. With a common
label h as in Step125 the remaining keys give these transfers.

* (0,1,h,0) adds at eight and subtracts at nine. (6,h,0,1) subtracts
  for demand at eight and adds for supply at nine. (8,h,0,1) does
  the same for nine-nine edges, counting both directions.
* For weights a=0,1 and b=2,3,4 use (a,b,0,1) on the edge and
  (a,b,1,1) on demand/supply. Subtract at the small end and add
  at the large end.
* For a=0 also use (−4,b,k,0) for k=0,1 per common neighbour
  and per common light respectively. These signed terms cancel.
  Use (−4,b,2,1) for ordinary demand/supply at codegree two and
  (−4,b,3,1) for the stronger demand/supply.

Thus the sum is at least 28A−28B+6C=32934. All noncancelling
coefficients are nonnegative. With magnitudes below 10¹⁰, twelve
positions and common counts at most twelve, signed 64-bit integers
suffice. Each individual score or upper bound is strictly negative.

| Degree | Assignments or masks | Maximum |
|---:|---:|---:|
|8|1040400|−101|
|9|25385540|−98|
|10|732327|−83|
|11|18847722|−96|
|12|503440487|−97|

Replay the imported H39 checks with `bash replay.sh` in `../../H39`
and `python3 -B Boundary63.py CACHE` there for the extra lemma.
Run `python3 -B Step126.py CACHE` here, where CACHE contains the
hash-checked seeds and catalogue. Without an argument the new
checker regenerates its inputs. It requires Python 3.11 and GNU
C++17. Independent discovery used a Round 17 row generator and
compressed counts, with the final check using direct enumeration.
