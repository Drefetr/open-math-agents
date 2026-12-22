# Testing a completed sign at fixed internal bare count

The function `completed(a,e,c,D,z,n,r,t)` in
[Completed.py](Completed.py) gives a necessary mask for one completed
successor. Intersect bitwise, at the same refinement, before joining
the two signs. Retain the original ID, transport, signs and the full
reduced key, including the union excess E. The function is independent
of E because it uses the induced marked graph, after the common
colourability and support hypotheses of [Zero](../round3/Zero.md)
have been established. It does not impose a correspondence between
vertices of alternative completions.

Here z counts **final** internal bare pairs and D is the final active
debt. The marked cut c has exterior support of size n. Its r inactive
vertices contribute the exact total t of deficits from bare degree
five. The bit with index X refers to the sum of positive parts of bare
degree minus nine on the 67−a−n pure exterior vertices. A set bit
certifies only passage of these tests.

## Additional zero bounds

Every 24-vertex K₄-free graph has a triangle-free ten-set. Otherwise
all neighbourhoods have size at most nine. Fix a vertex v of degree
d and retain a maximum independent set I in its link. Delete v and
the other neighbours. Every triangle-free set left extends by v,
so the remainder has triangle-free cap eight and at most 18 vertices
by [Nineteen](../../pure_neighbourhoods/five/Nineteen.md).
Consequently d−|I|≥5. The elementary Ramsey bounds at six and nine
vertices give only (d,|I|) = (8,3) or (9,4), both leaving 18 vertices.

By the additional order-18 rigidity in
[Caps](../../pure_neighbourhoods/five/Caps.md), the remainder has
minimum degree seven. Each vertex of I lost v and all its neighbours
in the link, so each has link degree at most one. But the other five
neighbours of v must each hit I by maximality, a contradiction.

Remove one endpoint of each internal bare pair in A. If a−z≥24
the preceding result supplies a safe ten. For a−z≥30 keep just
30 vertices of this bare-free remainder. They have degree sum at
most 8a+e≤268, hence a vertex of degree at most eight. As above,
delete that vertex and all but a maximum independent set of its
neighbours. This deletes at most six vertices. A triangle-free ten
in the remaining 24 or more extends to a safe eleven.

Pure vertices missing A form a triangle-free graph and can append
any independent set there to a safe set in A. Thus at most five
can miss A when a−z≥30, by the elementary independent-triple bound
on six vertices. Use at most eight when a−z≥24 or a≥27, and thirteen
otherwise, as in Zero. The new ten-set argument covers a=26,z≤2.
All safety assertions use inherited labels.

## Score and mask

Use the completed pure-neighbour caps and reverse floor of Zero
at each pure vertex, including its deletion payment. Also apply
[Residual](Residual.md) at every active root and every pure root
with a positive number p of active neighbours. In the latter bound
the same reverse floor used in Zero supplies a valid lower bound
on the required contact sum. Take the stronger of that calculation
and the elementary calculation of Residual. Both bound the same
constant slack.

With u=D−e−c, L=2u+e+c, the active subtotal before pricing is

    −(a−1)(84a+58L) − 58(8a+e) − 232z + 8(2u+c)
      − Residual.active(a,e,c,D,z).

Indeed the internal bare incidence count is exactly 2z. The refund
is the one in Zero. This formula applies to the entries with rate
field zero. At rate 175, instead use the active-root formula of
Residual before bounding the exterior sum of squares. Select the
best certified active affine price at that rate and charge each
exterior vertex separately. For bare and marked contacts p,j into
A, define

    g(p,j) = (p+⌊j/2⌋)² + (p+⌈j/2⌉)².

This lower bounds the sum of the squares in the two comparisons
because each bare contact occurs twice and each marked contact
once. The summed contribution is at least

    (a−p−j)g(p,j) + p g(p−1,j) + j g(p,j−1).

Subtract this amount multiplied by 2·175 on the scale 1000.
This replaces only the last, averaged square term in Residual.
For both types of test, apply the crossing price as follows. Add a price times p at each exterior vertex and
subtract that price times 5a−D−2z by counting all crossing bare
edges. This is an identity even at prices exceeding 116.

Let P=67−a−n and let Z be the bound on the number of pure vertices
missing A. Compute pure costs initially at L=0, then subtract
2L(P−Z) once. This is a relaxation since every hit costs an extra
2L. By permuting the pure vertices, only the first Z slots need
to allow p=0. For each slot maximise at each pair of excess and
degree-deficiency parity. The dynamic program adds excesses and
exclusive-ors parities. The sorted suffix masks return exactly the
indices for which the computed maximum reaches the specified score,
including any parity gaps.

Use all final mixed bare tuples in the permitted ranges of Zero
at the exact r and t. For n=1 the marked degree is c. At n=2 the
degrees are five and six with one edge joining them. Their bare
degrees lie between max(0,6−h) and 13−h for marked degree h.
At each tuple intersect all prices using the same tuple and
requiring odd total deficiency, including u. Then take the union
over tuples. The optimising pure populations and mixed placements
of bare edges may differ across prices. The test does not require
an optimisation solver or a claim of optimal prices.

Run the round-five replay in the README with assertions enabled.
This calculation, the ten-set lemma and its use here are outside
Lean. The original small-cap replays and the inherited contact
inequalities remain dependencies.
