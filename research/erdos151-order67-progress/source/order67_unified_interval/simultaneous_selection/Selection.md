# Simultaneous choices on the critical edge union

## Statement and scope

Use the hypotheses of Order67Lower33 including the project contact, critical
link, strict density, cut and triangle-free comparison inputs. The branch
here is noncolourable. The table below concerns the host **after signing
and saturation**. Start at 33–43 highs and use the separate upper exclusion
at 44 and above to stay in this interval. Equivalently, apply each column
directly whenever the resulting high count is as stated. Each entry bounds
the sum X of excesses of bare degrees above nine from below. All contributors
are pure in this host.

| Minimum witness order | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 22 |62|61|61|61|61|61|61|62|63|64|65|
| 24 |64|64|63|64|64|64|65|66|67|69|73|
| 24 with the 106-edge floor |65|64|64|65|65|65|66|67|69|73|75|
| 25, hypothetical |65|64|64|65|65|65|66|67|69|73|impossible|

The third row uses [Agent 1's frontier](../critical_transfer/Frontier.md)
only on the initial order-24 support. Every critical graph there spans the
support and has at least 106 edges, so E is at least 20. In this row at least
17 vertices have bare degree at least ten and at least 11 have bare degree
at least eleven. At reduced H=33 these counts are at least 18 and 13.
See Bounds.csv. Counts of removed and improved rows use the basic calculation
before the optional edge test. The last row stops at 42 by a ≤ 67−H.

## Reduction and columns

A good colouring has no monochromatic triangle. Follow Order67Middle and
[the integration audit](../integration/MiddleAudit.md). If some marked
edges can be signed so every touched triangle has both signs, delete the
negative edges. All positive edges are now bare. Every destroyed triangle
contains one of these edges, so safety implies earlier safety. Each
edge-minimal obstruction avoids the signing, since otherwise a good colouring
of its unsigned proper subgraph extends by the signs. Each of its edges has
an internal triangle. Thus all obstructions survive, and no new one arises.
Repeat until impossible, then add bare edges between nonadjacent pairs with
no common neighbour until no such pair remains. This gives diameter at most
two and 66 ≤ 13d, hence d ≥ 6. The critical edge union R and its positive
support A, order a and excess E are unchanged. H and X may increase, and
D may decrease. Use Reinsertion.md for a statement about the original X.

The triangle by marked-edge incidence matrix has independent columns over
the reals, since signs of a nonzero kernel vector would work. The matrix
for R with just its own triangles also has independent columns by restriction
to witnesses. A bipartite link at a vertex of positive marked degree gives
a kernel vector by alternating signs on its spokes. Hence each such link is
nonbipartite, triangle-free, with at least five positions and no isolates.
At degree five it is a five-cycle. Peel such stars one at a time, deleting
their five columns and five incident triangle rows. The square block is
invertible by full column rank, so the remaining matrix still has independent
columns. No positive degree falls below five in a single step, and R persists.
Write g for degree at peeling, or terminal degree for unpeeled vertices.
Counting the other ends of peeled edges gives
$$
\sum (h-g-5[g=5])=0.
$$

Each column has (b,h,k,r,g), where k is degree in R, f indicates activity,
q=max(0,k−8), w=2b+h and **r counts bare neighbours in A**. The number
of inactive lows is written inactive in the tables. The first eight
coordinates sum to (67,H,a,E,D,0,0,0) by the definitions, double counting
and peeling. The eighth is a reserved zero. Degree parity gives
Σ(13−d) ≥ 1. The remaining coordinates after the weighted score have
nonnegative sums, as proved below.

## Doubled contacts and clipping

Use the basic doubled floor L from Order67G11Verify.contacts, replacing
it at pure degrees 10, 11 and 12 by 122, 146 and 164 from
[the pure contact theorem](../../Order67G11TwentyFive.md). For root v
and outsider x, the raw value is 2B+U, where B counts bare contacts of x
into N(v), and U counts nonisolated common neighbours in the common
neighbourhood. The sum after clipping each value at four is at least L.

A middle vertex y on a bare first step supplies at most 2(b_y−1).
This is at most eight on A and 24 elsewhere. On a marked first step it
supplies at most w_y−1 less the number of closures, hence at most 18.
Indeed at h=5 the cycle gives two closures and at h≥6 at least one.
This proves the column filter 8r+24(b−r)+18h ≥ L.
Every marked triangle costs six oriented closures and there are at least
as many triangles as marked edges by rank. Similarly count only roots
in A, using internal rank on R for first steps in R and 18 elsewhere.
The sums of
$$
 C=2b(d-1)+h(h-4)-L,\qquad
 V=f((w-4)k+18(h-k)-L)+2r(b-1)
$$
therefore cover the total clipping losses at all roots and at active
roots respectively.

Here is the version of Agent 4's reversed-contact bound used in these rows.
For x pure with b≥10 its neighbourhood is independent. For v active outside
its closed neighbourhood let B,M count bare and marked contacts of v into
N(x). Forward from v to x the raw value is 2(B+M). In reverse the clipped
value is 2 min(B,2). Also ΣM ≥ 8r_x+Σq_y with the latter sum over active
neighbours y of x. Half the forward clipping is at least ΣM−F, where
F=2(66−b)−L/2 by the reverse floor. Thus we can subtract
2 max(0,8r−F) from both C and V.

Alternatively the zeros B=0 number at most z=(100,8,3,0) respectively at
b=10,11,12,13. An independent (14−b)-set of zeros would extend N(x) safely.
Use the trivial bound at ten, R(3,4)≤9 at eleven, K₄-freeness at twelve.
For the Ramsey bound, a triangle-free graph on nine vertices either has
a degree at least four, has a degree at most two leaving six nonneighbours,
or would be cubic on odd order. Use R(3,3)≤6 in the second case and take
complements. Active outsiders with just one bare contact y in N(x) are
independent for fixed y and extend N(x) minus y safely. There are at most
14−b per such y, or at most r_y when y is active. Hence use
$$
 F' = \min(F,(14-b)(b-r)+2z)
$$
in place of F, refunding twice the sum of r_y over active neighbours.
Across all x the refund is bounded by Σ 2fr(b−r). This proves both private
rows. In four more versions of V replace 8 by 8+u/4 for u=1,2,3,4,
refunding also 2f(b−r) max(0,u/4−q) per possible donor column, then multiply
by four. Each use is independent. The explicit column assertion for the
private V row plus 16(bf−r) yields 11E ≤ 6a+18H ≤ 918, hence even E ≤ 82.

## Projected rank after peeling

This uses Agent 2's crossing projection. Fix m' from 7 through 13.
Take S to be the unpeeled vertices outside A with 6≤g≤m'. At v in S,
let I and D' be the internal and external link positions, j=|D'| and
p_i the number of chords having i external ends. Keep only the columns
of edges meeting S. Rows with just v in S have rank j−λ on its crossing
columns, where λ is the dimension of alternating assignments on D'.
The others count at most p₁/2+p₀/3 per vertex on summing. The column count
is Σ(j+|I|/2). Multiplying the difference by six gives nonnegative sum for
$$
 \phi=2p_0+3p_1-3|I|-6\lambda.
$$
Choose all internal edges or just those with no internal common neighbour.
For each chosen edge subtract a reference external triangle row from all
its other external triangle rows, if any. These differences have only
crossing columns. At each endpoint they impose equality among the external
neighbours of the opposite position. Let μ be the dimension after those
equalities and z the number of equalities used at that endpoint, summed
over chosen incident edges. The total number of differences is Σz/2.
Projecting onto each crossing block gives rank at most Σ(j−μ) for the
differences and the one-vertex rows together. Thus φ+C also has nonnegative
sum for either choice, with C=6(λ−μ)−3z. So does
$$
 \Omega=32\phi+(44/3)C_{\rm all}+4C_0
$$
by a nonnegative combination of the three estimates.

For g=6,7 enumerate from a shortest chordless odd cycle by adjoining
positions with independent earlier neighbours. Reject isolates at the end.
The maxima by j are (−128,−128,−96,−28,12,40,0) and
(−32,−32,32,88,128,168,80,0). For larger links, maximum degree is at most
g−3 since otherwise the link is bipartite. A shortest odd cycle of length s
has at most two neighbours on it per outside position, by odd gaps.
Mantel on the other positions gives at most s+2(g−s)+⌊(g−s)²/4⌋ chords,
at most ⌊(g−1)²/4⌋+1. Enumerate p₂,p₁ with these and the bipartite cut and
degree bounds, maximizing p₀ using Mantel and the degree bound, and require
no isolates in aggregate. Use λ≥max(j−p₂,[1≤j≤4]), z_all≥max(0,p₁−|I|),
and λ−μ≤min(λ,z). Hence C_all≤3 min(λ,2λ−z_all), C₀≤3λ. The resulting
bound decreases with λ. For each nonnegative price c charge max(Ω−cj) in S
and c(g−k) on the unpeeled complement. Every crossing has a non-R end
incidence there. This proves all rank rows.

## Recompute and restart

Use inherited labels in the comparisons. Each node at depth j recomputes
the union of the surviving witnesses. Its support has order t≥m and
even excess e, with 2e>t. For a single witness use TenPrice.md under
Order67Lower30, including 760t≤1524e and evenness at 22 and 23.
If it misses vertices of the union, at most twelve are missed and the
cut to them has size at least eight. Indeed a witness through a missed
vertex spans this cut since its order is greater than twelve. Apply the
project critical cut lemma. This adds at least eight excess, proving the
strict inequality for the union.

Let y=5−b at a candidate, where b is its current bare degree and q=k−8.
Then 0≤q≤y≤5. The new total deficit is at most D+5−2y, since at most
5−y bare neighbours remain active and this vertex's y disappears.
If a nonempty child remains, write c for the number lost, including the
candidate, u for nonlights lost and l=c−u for lights lost. Put
$$
 s=u+q-[q>0],\quad
 B=\min(\lfloor l(l+1)/4\rfloor,3l,\tbinom l2),\quad
 M=\min(\lfloor c^2/3\rfloor,\lfloor u^2/3\rfloor+ul+B).
$$
Here s is a lower bound on the lost excess degrees. M bounds the edges
lost internally by Turán and the light-edge lemma in LiveDeletion.md.
The lemma applies to R because a witness at a light contains its entire
star, hence also the stars of each light neighbour. The excess drop is
at least the next even integer at or above
$$
 \max(8+s,8c+2s-2M,s+8l-2B-ul).
$$
These follow by counting the cut, summing lost degrees and counting only
the light ends of the cut respectively. Losing additional R edges between
survivors can only help. Minimize over u respecting the candidate type.
In particular the drop in t+e is at least 9+2q. Empty children are handled
separately, regardless of these bounds.

At a terminal restriction take the two triangle-free comparisons using
the bare edges and the two respective colours. Independent sets there
are safe, so their independence numbers are at most 13. Use the strengthened
T₁₂ inputs of Order67Lower30 at orders 41–66 as in UpperFloor.cpp.
With θ zero through nine and 6,16,30,44 thereafter, define
$$
 P(w)=(\theta(\lfloor w/2\rfloor)+\theta(\lceil w/2\rceil))/2,
 \qquad Q=29W-\sum P(w).
$$
The comparison degrees sum to w pointwise. By convexity Q is at least
the average sum of h(i)=58i−θ(i) over the two comparisons. Each comparison
of order n satisfies Σf(i)≤0 with f(i)=2(i²+T₁₂(n−1−i))−ni, by summing
the edge counts outside closed neighbourhoods. Tree.cpp takes the best
r among the lower bounds ceil(n min_i(h(i)+αf(i))) at the tested
nonnegative rational α. Its terminal loss at depth j is 29(1336−52j)−r.
The ordinary edge floors are regenerated separately by the same argument.

Each deletion reduces W by twice the selected current weight.
All active weights are at most 18 so their penalties vanish. A bare neighbour
loses at most 14 penalty. Each additional marked neighbour outside the
critical star costs at most seven and supplies an extra 58 in the width
drop. Consequently Q decreases by at least
29(36−4y+2q)−14(5−y), giving shifted cost 534+102y−58q.
An upper bound L on shifted costs plus terminal loss proves
$$
 Q_{\rm initial}+L\ge 29\cdot1336.
$$

For each (j,t,e,D) take the maximum child loss over allowed c,e',D' for
**each** possible candidate type and incoming count. A prefix maximum in
e',D' permits arbitrary lower values at fixed child order. The alternative
of immediate termination is always included. If l' vertices designate
this candidate as forcing their departure, c≥1+l'. Three tests give
independent bounds on the best choice.

1. Ignore designation counts. This includes choices by degree, weight and
   deficit, even when the corresponding maxima occur at different vertices.
2. Have each light designate all eight neighbours. A light receives at
   most six such designations.
3. Also have each nine designate four forcing neighbours. This uses
   NineLoss.py as in StrongerDeletion.md. A surviving witness at a nine
   after deletion of a neighbour uses its entire remaining star, so the
   necessary eight-link test applies inside the old R link.

At a proposed upper threshold on total remaining loss, suppose every
candidate fails. For each q,y take the largest compatible incoming count
l' among failing choices, discarding impossible types. For several
nonnegative integers b' form the maximum of
12(l'−outgoing)−b'y at each q. The actual sum is −b'D. At fixed mass t
and moment e the upper envelope is attained on one or two q values,
by perturbing three positive masses preserving both equations. Tree.cpp
checks all such pairs by cross multiplication. A strict shortfall certifies
the threshold. This is an existence proof of a good first choice followed
by the recursively selected continuation. No two trials have to leave
equal terminal populations or admit a common colouring. The weightOnly
comparison removes designation tests at the initial step alone, retaining
the same children. The improves_X count compares these two calculations.

## Integer replay

Run `python3 -B Select.py` with C++17 g++ and assertions enabled.
For each of X, the number with b≥10 and the number with b≥11, verify the
integer price vectors in Prices.json on all 792 individual columns.
Each scalar product is at most 10⁷ times the local objective, and prices
on lower bounds have nonnegative sign. Sum over the population, substitute
the equality values and lower bounds above, maximize over the vectors,
then round up. A row is eliminated if X>4H or either count exceeds H.
No solver output is trusted. Reduced.csv retains conditional minima at
fixed m,H,a,E and gives the extreme surviving D values. Intermediate D
values need not survive. The optional argument `--all states.csv` emits
all 631,775 rows, including D, unfocused and simultaneous losses,
the two X bounds, both counts and the exclusion mechanism. The optional
order-24 edge test is applied in the X24, pure24 and eleven24 summary
columns at m=24 only. For individual rows discard a=24,E<20 there.
