# Complementary signed hosts before diameter completion

Assume the noncolourable branch, original H = 33, the project hypotheses
of Selection.md and the 514 original triples of Open33.csv. Let A be the
support of the critical union R, with order a and excess E. Use subscripts
0, +, − for the original host and two hosts **before** any bare edge
insertions. A later completion may have a larger H and X.

## Reversing an entire signing

Use the signing procedure in Selection.md until no nonempty signing remains.
Look back at the original marked edges that changed. Give every deleted
edge sign minus and every newly bare edge sign plus. This includes edges
which became bare because they lost all their triangles. An original
triangle touched by any of these edges had a first step of destruction.
The two opposite signs present then both persist in this retrospective
labelling. Thus the single partial signing just defined is valid. Every
unchanged marked edge still occurs in an entirely unchanged triangle.

Reverse all signs, or reverse them separately on any components of the
graph on changed edges joining two in a common original triangle. Every
touched triangle still contains both signs. Delete the new negatives
from the original host. Every destroyed triangle contains a new bare
edge and every old bare edge remains bare, so a safe set in this host
would have been safe originally. The unchanged marked graph is identical
for all choices, hence it still has no nonempty signing. Each critical
witness avoids the changed edges by extension of a colouring on its
proper subgraph. There are no new witnesses. In particular a changed
edge has no common neighbour via two retained marked edges, even in R.

## Coupled column constraints

Write h for the common final marked degree, and let p and n count the
positive and negative incident edits in one choice. The two opposite
choices satisfy at each vertex
\[
 h_0=h+p+n,\qquad b_+=b_0+p,\quad b_-=b_0+n,\qquad
 d_+=d_0-n,\quad d_-=d_0-p,\qquad w_++w_-=2w_0.
\]
In particular w = 2b+h gives equal average weighted degree even when
the final populations have different high counts. The bare increments
sum over all vertices to twice the number of changed marked edges.
Within A let e be the common final induced marked excess and let m count
the final marked boundary edges. Then
\[
 2D_0-D_+-D_-=(e_0-e)+(m_0-m).
\]
The first summand counts both ends of the changed internal edges and
the second counts one end of each changed boundary edge. Thus there
is a sign choice reducing D by at least half the right side rounded up.
Further bare insertion reduces D by exactly its number of endpoints
in A, preserving e and m.

All promotions are among the 34−a original inactive lows. Let t be
6, 10 or 11, and use the indicator convention [condition]. At each
original vertex the number of threshold hits on the two sides lies
between
\[
 [b_0\ge t]+[2b_0+h_0-h>2(t-1)]
 \quad\hbox{and}\quad
 [b_0+h_0-h\ge t]+[2b_0+h_0-h\ge2t].
\]
Indeed each side lies between b₀ and b₀+h₀−h and their sum is fixed.
For t=6 sum over inactive lows to bound H₊+H₋−66. For t≥10 each
original low contributes at most once since 2b₀+h₀≤18. If it does
contribute then the opposite total degree is at most 18−t. A vertex
reaching a threshold t≥10 must be pure on both sides since positive
marked degree there is at least five.

## Integer bounds without diameter

For each side apply Selection.md and its critical deletion table with
minimum order 24. Here H≥33 by monotonicity and H≤43 by completing
that side and applying the separate high-count upper theorem.
The independent-column, peeling, comparison and contact arguments
apply directly. For the contact floor use only the basic
Order67G11Verify.contacts throughout, justified by
strongContactFloor_le_lambdaSum in Order67G11CoreCharge.lean. The
private-contact bounds use only safety, K₄-freeness and degree bounds.
Keep also all columns of degree below six. These additions are pure
degrees 0 through 5 and the case (b,h)=(0,5), which has g=5. The
checker replaces all pure columns with b≥10 and retains all applicable
r values using the basic contact filter. It tests every price against
all 814 resulting columns by integer arithmetic, using the same coordinate
order, normalization and signs as Select.py.

The CSV bounds are conditional on H,a,E,D for this particular side.
The projection keeps E in the original E_values list and E≤D≤D₀,
with a≤67−H. The following minima take the full projected range of D.
Here P and J count vertices with b≥10 and b≥11.

| H | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| X |65|64|64|65|65|65|66|67|69|73|75|
| P |18|17|17|17|17|17|17|18|18|19|20|
| J |14|14|14|13|13|13|12|12|11|11|12|

For each original vertex convexity gives
\[
 (b_+-9)_++(b_--9)_+\le (b_0-9)_+ + (d_0-h-9)_+ .
\]
Here the positive part is written with a subscript +. Sum over the
complement of A and apply the two X bounds. In particular
\[
 X_0+\sum_{v\notin A}(d_0(v)-9)_+\ \ge\ 128.
\]
For P and J sum the threshold upper bounds above. Thus a pair of
signed successors constrains the original population even if H changes.
The two sides may use independent deletion strategies and colourings.
These estimates are necessary conditions. They do not by themselves
eliminate a high count.

Run `python3 -B BeforeCompletion.py` with assertions enabled, Python
3.10 or newer and g++ supporting C++17. The checker rebuilds the loss
table, validates the prices in BeforeCompletion.json and checks all
3,978 conditional rows of BeforeCompletion.csv. The option `--write`
regenerates the CSV.
