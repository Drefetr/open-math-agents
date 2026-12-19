# Simultaneous insertion with bare obstructions at 28 active lows

Run `python3 -B Hall.py` here. No library inputs, external solvers or
floating-point arithmetic are needed for the certificate. The deductions
are conditional on the private-group bounds in
`integration/round3/Private.md`. They are outside Lean.

Take 28 vertices A of internal marked minimum degree eight in the
order-67 K₄-free host of maximum degree 13 with no safe fourteen.
Require a good colouring of the inherited marked graph on the 39
outside vertices Y. At reduced H=39 with all lows active this follows
already from the marked degree cap seven on the highs and the
minimum degree of a minimal witness. Bare and marked labels stay fixed.

Let e be twice the number of induced marked edges minus 224, B the
number of internal bare edges, u total degree slack on A and m the
marked crossing count, so D=e+u+m. All internal degrees d count
both kinds of edges. Write l for the internal bare degree. In
particular l≤d−8.

Each output row gives a flag, t, 2v, s, g and the right side for

    t e + 2v B + s u + g m ≤ 28 C + 39 R.

Flag zero applies only at m=0. In particular 210(e+2B)+150u+21m ≤ 9570,
so e+2B≤44 by parity. The stronger individual prices, with e≥18 and
m either zero or at least five by the reduced cut argument, give at
e+2B=44 only u=0 and B≥9. At e=42 they force B=0 and u≤1.
These are induced-edge results, independent of the order of a particular
critical witness. Each unit of u or m is charged only once.

## Private groups and insertions

Use the construction of `inactive_recurrence/Coverage.md` on a safe
set S of d anchors in A. Write w for exterior coverage clipped at two,
c for the number of distinct contacts, and q for c less the sum of
maximum independent set sizes among the marked singles of each anchor.
The independent sets here are in the host. Each anchor has at most five
exterior contacts. The audited private-group table gives 39−q≤Z[d] and
w≥floor(d,q) in the checker, using the weaker entry 40 at (8,16).
Indeed the unreached and selected vertices play the role of W and the
bare singles form the private groups. The number of marked singles is
at most twice the number selected plus the number of anchors with five
marked singles, as a triangle-free set of at most five contains an
independent set of at least half its size rounded down, and at least
two when of size three. In particular at least two fifths of all marked
singles are selected. The comparison graph on Y is triangle-free and
every independent set in it is safe. The table needs no purity condition.

Price S by Uw+Vq and minimise the resulting lower bound over q to get
F[d]. Here U,V are local prices, unrelated to the union edge count.
Let L(x) be the neighbourhood in A of x in A. It is safe, since each
edge among its vertices lies in a triangle with x, and a triangle
within it would create a K₄.

Fix y in Y with two or three contacts in A and at most one marked
contact. These contacts are independent, since an adjacency would mark
both spokes. At each contact x consider adding some other contacts
simultaneously to L(x). An individual partner p works if it shares at
most one inner neighbour z with x and, if z exists, pz is marked.
There is no internal bare edge or triangle created by simultaneous
insertion, by independence of the partners.

For r additions with total exterior capacity a (the sum of 13 minus
their inner degrees), w increases by at most a and q by at most
a+1−r. Each new incidence can reach at most one new vertex or lower one
independence number by at most one. The r incidences at y together
increase q by at most one since y was unreached. If m=0 then q=c and
the new private groups give a sharper gain bound. At r=1 there are at
most 13−d newly reached contacts since all are private. At r=2 at
most 2(12−d) newly reached contacts are private, hence the gain is at
most floor(a/2)+12−d. These private bounds follow by replacing a single
anchor of the enlarged safe set by all its bare singles.

The checker takes the r partners of highest degree for every possible r.
For each initial q it raises the required w using the enlarged floor at
all allowed enlarged q, subtracting a. An enlargement past thirteen or
an impossible lower bound eliminates that q. Minimise the resulting
Uw+Vq with w≤5d, subtract F[d] and divide by 13−d. This gives the
payment at incidence xy. The sum of payments over y is at most the
actual price excess at x, because x has at most 13−d such incidences.
An impossible configuration allows any positive payment.

## Charging the same bare obstruction at both ends

Let k be the number of contacts of y, j the number of marked ones, and
p their sorted inner degrees. Put D' equal to their sum. Count overlap
η beyond the first position and T beyond the second in their inner
neighbourhoods. Let M count inner centres with exactly one contact
to y in their neighbourhood, via a marked spoke of y. Relative to
(U+V)D' the total loss in price is at least

    Vη + UT + (2V/5) M.

This inequality is after summing over y, since the two-fifths selection
bound need only hold in total. Use η≥max(0,D'−28+k−j[j≥2]) because
a contact can lie in the union only when it and another are marked.
Also T≥max(0,D'−2(28−k+j)). Repeated positions use 2η−T incidences
and at most η marked ones when j=1. Thus M is at least the positive
part of the sum of the j smallest degrees less these deductions. The
substituted bound is nondecreasing in η and T. The checker also uses
the weaker V(D'−28) at k≥6.

For k in {2,3} and j≤1 classify each pair by its common inner neighbours.
An empty intersection or a single common position with neither spoke
bare uses state 0. A singleton with bare spokes uses the two-bit mask
1, 2 or 3 recording exactly which ends have a bare spoke. At least two
common positions use state 4. Each permitted direction of insertion
is used as above. For a triple, try the count of common triple positions
clipped at two. Each such position contributes two to η and one to T.
Each pair additionally needs at least the positive part of its minimum
intersection size minus that triple count. Extra states included by the
checker relax these conditions.

Each contact of degree d with at least one flag on its side can spend
a reserve A[d]. If it has two flags and no triple position, it needs
two distinct inner bare neighbours. It may then also spend B[d].
These price arrays are named a8 through a12 and b8 through b11 in the
file, with B[12]=0. They are separate from the scalar bare edge count.

A state-3 pair needs a shared bare neighbour z. For each fixed y and z
let r be the number of z's inner bare neighbours meeting y. Charge at
most (r−1)₊ units to z. With no triple position, each state-3 pair has
its own z. With a triple position, all such pairs use that position
and at most two units are charged, even for three state-3 pairs. Thus
the checker can spend H times the number of these units. The price H
is local to the certificate. Over all y the number of units at z is
at most 4(l−1)₊. Indeed ignore one fixed bare neighbour of z. Every
unit can be paid by a different incidence of a remaining bare neighbour
with y, and each such neighbour has degree at least nine inside A.

For each y the loss plus payments and these allocated reserves covers
the sum of the contact prices P[d] plus gj−R. Scale factors of 60
clear all denominators. The vertex check for slack σ and n=13−d−σ is

    n((U+V)d−P[d]+A[d][l≥1]+B[d][l≥2]) + 4H(l−1)₊
        + t(d−8−l)+vl+sσ ≤ F[d]+C.

At d=13 the first term is zero. Summing over A and Y proves the
displayed inequality since all payments are covered by actual excess
and all reserves have been budgeted. No choice of partners at one
incidence is required at another incidence. The last two output tables
are separate projections at e+2B in {44,42}, with e≥18 and u+m≤34.
