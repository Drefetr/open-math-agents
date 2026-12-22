# Reduced H = 38 has no 28-active case

**Theorem.** Under the [H38 reduction and incoming projection](../README.md),
the noncolourable graph has all 29 lows active. At 28 actives the sole
inactive low and the mixed highs cannot be placed consistently with
the pure neighbourhoods of a single host. This excludes all 140
remaining records at a = 28. It does not preclude an individual
order-28 witness in a union on 29 vertices.

This is a computer-assisted proof outside Lean. It uses the previous
H38 results and their imports. It has no implication here for the
original high count H₀ or for the colourable case.

| Unit | Incoming H38 | Removed here | Left |
|---|---:|---:|---:|
| (H,a,E,D) | 216 | 64 | 152 |
| (H,a,E) | 15 | 5 | 10 |
| (H,a,E,D,e,j) | 714 | 140 | 574 |
| Record/X pairs | 6,100 | 781 | 5,319 |

Run from the checkout root with CPython 3.11 or newer and assertions
enabled. The second command alone verifies this step against its
pinned input. The first replays the prior reduction and uses GNU C++17.

    python3 -B order67_unified_interval/by_high/H38/Check.py
    python3 -B order67_unified_interval/by_high/H38/active28/Check.py

The second checker uses only the standard library and repository sources.
Append --emit to it to reproduce the CSVs. All 59 residual (a,U,I,j)
groups in [Groups.csv](Groups.csv) have a = 29. For j = 1, U = 127
through 132 allows I from U through 135. For U = 133 through 136,
both j = 1 and j = 2 allow I from U through 136. Every a = 29 mask
is carried forward unchanged. The first untested key here is
(38,29,22,22,22,1), U = I = 127 and X = 85 through 115. These are
projections only. No graph is asserted.

## Intake and definitions

The previous publication is 180f9a38e639dec7c147377ddc9df2cf7da60ec3.
The new fetch at c53a340ca6216b5cb7eb74434019b77f83303cca added H36.
The next at cbee09d7804cd2ad5179752ecb532033f34ccf3d added the H34
collision audit and H35 model changes. Neither changes the H38
input. The H36 terminal model and its separate order-29 work are
unneeded for this 28-active test. The [prior source ledger](../README.md)
covers Round 17 at 1a9cb153674c52b2dcffd1f548fa3be8e15a7915.
The input [After.csv.gz](../After.csv.gz) has SHA-256

    0e875b1528b5d49fd0431cccc086c014813cc482fa3b6098f989d5f444e853ff

Work throughout in the same completed reduced K₄-free graph on 67
vertices. It has diameter at most two, degrees six through thirteen,
no safe fourteen, and no nonempty partial signing splitting every
touched triangle. A bare edge lies in no triangle. A safe set
avoids bare edges and triangles. Marked edges, including their
labels in any restriction, are inherited. A high has at least
six incident bare edges. X is the sum of (d−9)₊ over pure highs.

Let A be the union support of all minimal noncolourable marked
witnesses, now of size 28. Every witness spans A by the
[previous exclusion of a 27-set](../Coverage.md) and the imported
order floor. Its own size M is at least 125 by [Raise28](../Raise28.md).
Thus 125 ≤ M ≤ U = 112+E/2 ≤ I = 112+e/2 ≤ 129. Each active has
at least eight internal marked neighbours. Deleting **any** active
leaves a colourable inherited restriction, since a minimal witness
surviving there would already have been minimal in the original host.

Write b,h for bare and marked degrees, w = 2b+h and W = Σw.
The positive marked vertices C are A, the sole inactive low v,
and m mixed highs. The remaining Y = 38−m vertices are pure highs.
Here n = |C| = 29+m. In the code I,M also serve as class tags for
the inactive vertex and mixed highs. The low v has h>0 by minimum
degree. Every positive marked link is triangle-free, with no
bipartite component by signing its spokes alternately. Thus h≥5,
with h≤7 on mixed highs and bare degree at most eight there.
Write S=h(v), T for the mixed marked sum, c for the marked cut of A,
u for total active degree slack from 13, and D for the sum of 5−b
on A. Then u=D−e−c. By [SmallCut](../../../simultaneous_selection/transition/SmallCut.md)
c≥5. By [Hall38](../Hall38.md), the bare edge count inside A obeys

    2128 B_A ≤ 53240 − 1240e − 820u − 50c ≤ 20750.

Hence B_A≤9 and the bare edge count in C is at most B=14+8m.

### The first case

At D=31 necessarily E=e=26, M=U=I=125, c=5 and u=0.
Every vertex in A has degree thirteen and every witness is the
full induced marked graph on A. SmallCut, also checked by the
exterior enumeration, gives m=0 and S=5. The five marked neighbours
of v induce a nonbipartite triangle-free graph, hence exactly a
five-cycle. The checker independently enumerates the 12 labelled
possibilities. The cycle contributes exactly five link edges at v.
The same link parameter pays for conflicts and lost two-step paths
below. No identification of the cycle vertices or their critical
degrees is needed. An aggregate price can even permit mixtures of
inactive types with mean degree five, since every such type has
marked degree at least five.

Here W≤1172+2X with W divisible by four. For X = 92–99, 100–101,
102–103 and 104–109 the chosen width caps are respectively
1371, 1372, 1376 and 1388. The first, second and third certificates
use the repaired incidence bound below. The fourth uses the angle
bound. The same procedure also covers every larger D in this slice.

## Exterior and width

For each incoming bit take every 0≤m≤38−⌈X/4⌉, and 5≤c≤D−e.
Here X≥89 gives m≤15. Apply [Peeling](../../../inactive_recurrence/round5/Peeling.md)
and [Placement](../../../inactive_recurrence/round5/Placement.py)
to the complete reduced graph. Each tested exterior subset has at
most 16 positions and at most one marked degree above seven. Apply
the cut and internal edge tests to the singleton, mixed set and
their union. The [mixed cut](../../../inactive_recurrence/closure43/Peeling.md)
is at least 10m−T. The second enumeration chooses i edges between
v and mixed highs, a₀ from v into A and z inside the mixed highs.
Then S=i+a₀, the mixed cut is b₀=c−a₀+i and T=b₀+2z. Every integer
sum from 5m to 7m is available before the cut tests. The two
enumerations agree on exactly the same (S,T) for each (m,c).

The active width is 504−D−u. The other positive classes contribute
at most min(10+S,26−S)+26m−T. The pure contribution is at most
18Y+2X. Consequently

    W ≤ 1206−D−u−|S−8|+8m−T+2X,
    W ≡ e+c+S+T (mod 4).

Indeed the marked degree sum is 224+e+c+S+T and each bare edge
contributes four. Round down in this residue class. The checker
independently rounds down the ordinary degree sum to even and
deducts the marked degree sum from twice that total. Group by m
and the least available certificate cap covering this bound. Identical
(m,cap,e+c,D,X,S,T,u,e+c+S+T) need testing only once. This gives
22,509 projected tuples. All m≥9 already fail the exterior tests.

## A common table of pure neighbourhoods

Use the common-host [incidence system](../../../inactive_recurrence/round5/README.md)
and the [contact](../../H37/Contact.md) and [private group](../../H37/Stars.md)
inequalities at n=29+m and Y=38−m. The collision term is replaced
as proved below. No H37 exclusion or H37 price is imported.
Here are the constraints used by the certificates.

* A positive type (class,b,h,R) has R bare neighbours in C and
  t=b−R neighbours among the pure highs. A pure type (d,p) has p
  neighbours in C. Match the slots at both ends of every pure to
  positive incidence and both ends of every pure to pure edge,
  counting the diagonal twice. Match the four populations, total
  active h−8, D, X, S, T, u and total marked degree less 224. The
  right side named e in the table is **e+c**.
* For each positive type use the number L of edges in its marked
  link. This is at least h by nonbipartiteness of every component,
  and at least ten in A by the critical sublink lemma in Stars.
  It is at most floor((h−1)²/4)+1 by the shortest odd cycle bound
  there. Match tL to the L sum over pure incidences of this type.
* For a pure centre y let F=N(y), an independent set. At each of the
  n−p users in C outside F count bare and marked hits b′,h′ into F.
  Write S₀=Σb′, M₀=Σh′, δ=Σ(2−b′)₊ and τ=Σ(b′+h′−2)₊.
  Diameter gives b′+h′≥1. S₀ is the sum of R at positive anchors
  and p at pure anchors. M₀ sums h at positive anchors. The cost
  column has mass 2τ. Require S₀+δ≥2(n−p), τ≥M₀−δ and
  τ≥S₀+M₀−2(n−p). For the bounds on δ, the raw demand Σ_F(b−1)
  and the maximum 17−d low anchors at d≥10 use the
  [pure direction](../../../active_contacts/Coefficients.md) and
  [anchor bounds](../../../pure_neighbourhoods/AnchorDemand.md).
  These apply to the original pure neighbourhood. At d=12 use
  the low-user deficit cap 25 only when m=0, otherwise 26.
* The users with zero or one bare hit are zeros and singles.
  Use the [simultaneous restoration bounds](../../../inactive_recurrence/round5/High.md)
  on all these C users. For d=11,12 take z zeros, i singles at
  pure anchors, j′ at positive anchors, k=(i−d+p)₊+(j′−p)₊.
  Thus δ=2z+i+j′. Each group has size at most 14−d. Conflicts
  are bare edges or pairs completing a triangle at an anchor.
  The capacity is B+Σ(L−R) on the positive anchors, since the
  counted R edges cannot be conflicts. Use the double and triple
  lower bounds in High and the zero versus group capacity
  B+(13−d)(M₀−z). These insertion arguments require only no safe
  fourteen and K₄-freeness. They do not require all users to be
  active. For d=12 use the [three-zero charges](../../../inactive_recurrence/round5/README.md)
  and the Stars threshold h+R≥k+z+1 for each zero. In particular
  each such vertex can occur at most Y−t times. The independent
  scalar audit checks all permitted counts before dominance pruning.

### Two separate charges on positive starts

Use the doubled floor of [MiddleAudit](../../../integration/MiddleAudit.md)
for a positive start, with eight guaranteed critical positions on A
and zero elsewhere. Denote it by Fᵥ. For a nonadjacent outsider the
charge is the smaller of four and twice its bare hits plus the number
of nonisolated positions of its common graph with the start. Count
two-step paths as in [Contacts](../../../active_contacts/Contacts.md).
Bare final steps pay two, marked pairs one before closures and
isolation, and bare then marked pays zero. The total before the
marked losses, after clipping towards pure targets and paying the
floors, is

    P = Σ_C [2R(b−1)+h(w−1)−Fᵥ] + Σ_pure 2p(d−1) − 2Σ_pure τ.

The angle row deducts from P at each positive middle the larger of
2L and the lost orientation bound from [Contact](../../H37/Contact.md).
This is the completion of the triangle-free link to maximality.
For h≤10 the bound is min(3h+[h odd],4h−q) with q=8 in A and
10 elsewhere. For h≥11 use 4h−q. Every active link contains a
critical link with at least two uncut edges in every bipartition.

For the incidence row deduct instead 3Σ_C h, valid because the
triangle versus marked-edge incidence matrix has independent
columns. A nonzero real kernel vector gives a partial signing
by taking signs. Thus there are at least as many triangles as
marked edges, and each triangle costs six oriented closures.
Now deduct h at each degree-thirteen positive start. To justify
this last saving allow the following reimbursements.


At a saturated start r, the deficit allowances in the floor are
two per position of its safe thirteen. Removing a position repairs
an assigned outsider. The charges are two for a unique bare hit
with no nonisolates, one at each end of the unique common edge,
or one at the centre of the common two-edge path. Two users
assigned to the same position must be adjacent, since otherwise
both replace it. Thus a bare repair is alone, and there are at
most two nonbare assignments by K₄-freeness. Save one unit on
each marked position y except for bare repairs and collisions of
two nonbare assignments.

If x,z collide, their edge is marked through y. They must have
another common witness q in N(r) after removing y, or they could
replace y. Then q misses y by K₄-freeness. It is isolated in
both common graphs, since all nonisolates other than y would be
adjacent to y. If rq is marked pay half a unit per isolated marked
path through q. Each user gets at most two assignments. These
losses are available in the incidence row independently of the
angle row.

**Bare-spoke correction.** If rq is bare, q is positive through
the triangle qxz. Pay the collision from the oriented triple
(y,r,q). A bare repair at the marked position r of start y to
a positive user q′ uses (y,r,q′). These continuations must differ,
since xz is an edge in the common graph for y,q. At most one
collision and one direct repair can arise per oriented marked
edge. The [H35 allowance](../../H35/Proof.md) of hR at each
positive middle therefore suffices. This avoids the smaller
one-credit step discussed in the [H34 audit](../../H34/README.md).
The same reasoning gives the transferable refinement
h min(R,1+[b+h=13]) since the reverse collision needs a saturated
middle. All certificates here use the larger hR allowance.

A bare repair to a pure y at a marked position gives a C user
having a single contact, marked, into F=N(y). Give the actual
number of these repairs its own nonnegative column. It is bounded
by the number of zeros, and by the number of users with one
contact, namely 2(n−p)−S₀−M₀+τ. At most 14−d can use each
positive anchor, by restoring its users in its safe neighbourhood
together with the untouched anchors. At d=12 with three zeros,
each pair requires a different anchor witnessing a triangle, so
no such repair is possible. This proves the one and zeroP rows.

### Common deletions

All actives are common. Use [deletion_rows](../../../active_contacts/deletion_rows.py)
and the imported triangle-free edge floors F₁₂ there. Deleting an
active leaves two triangle-free comparisons, one per marked colour
together with the bare edges. Independent sets are safe, so their
orders are at most thirteen. In either comparison on 66 vertices
with degrees k, summing the closed-neighbourhood deletions gives

    Σ [2k² + 2F₁₂(65−k) − 66k] ≤ 0.

Indeed the edge loss is the sum of neighbour degrees by triangle
freeness. Minimise the sum of two brackets at fixed degree sum w
to get g=phi(1). Average by summing over all 28 possible deletions.
A target pays (28−[active])g(w) before lost contacts, then
g(w−1)−g(w) for at least eight marked hits if active. Count the
exact pure bare hits from A at g(w−2)−g(w), and at least 100 for
each bare step from A into C by direct evaluation at w≤21. All
uncounted costs are nonnegative. The phi row negates this charge.

Deleting a pure y and F removes exactly twice the sum of w on
F since F is independent. If F hits A, comparisons are available
immediately. Otherwise allow one further deletion of an active
with at least nine marked neighbours, available in the spanning
witness by its edge count. Each independent set could adjoin y,
so it has size at most twelve. With pₐ active anchors this gives

    W − 2Σ_F w ≥ L(d,pₐ),
    L(d,q) = min {4 F₁₂(66−d−i) + 18i : 0≤i≤[q=0]}.

Charge L(d,p) and if 1≤p≤m+1 reimburse each nonactive positive
anchor by ceil((L(d,p)−L(d,0))/p). Only the case of p such
anchors needs a refund. Sum over each pure type using the cap
on W for the sh rows, and jointly over all pure vertices using
the actual W for the joint row. On each pure edge the two
directions are both charged. The symbol U in the checker functions
for these rows means the width cap, separate from the union size.

## Verification and accounting

[Prices.json.gz](Prices.json.gz) lists (m,width cap,sparse integer
prices) in the order of [Bounds.csv](Bounds.csv). Each entry
uses named rows, with nested arrays for tuple labels. Numerical
linear optimisation proposed the prices. The proof uses only
integer arithmetic. In particular, for an inequality with left
side at least its right side the multiplier must be nonpositive.
Equality multipliers are unrestricted.

[Matrix.py](Matrix.py) constructs the columns. [Audit.py](Audit.py)
reconstructs their prices separately by scalar formulas, testing
every allowed integer link size and all private counts without
dominance pruning. They agree on every minimum, capped above by
zero. For minimum −d₀ the priced right side plus 20000d₀ must
be nonnegative. Indeed total column mass is bounded by 67 vertices,
435 edges, 38 private options, 2·38·13² clipping units and
38·37 repair units. These sum to less than 20,000. Link interpolation
at endpoints and the integral kink of the angle bound preserves
mass. The most favourable adjusted right side among all the
tested tuples is **−7,700,619,513**. This is the contradiction.

Bounds.csv reports the width cap, column count, distinct projected
placements, number at D=31, minimum column price and greatest
adjusted right side per certificate. [Removed.csv.gz](Removed.csv.gz)
uses the six input keys, decimal removed mask and lemma C5 for
D=31 or STAR28 for the other records. Both IDs use the entire
price family as applicable. [After.csv.gz](After.csv.gz) has the
original schema, decimal bit X of Xmask, exact first and last
bits, and near equal to bits 67–80 shifted down by 67. Groups.csv
reports the bitwise union and its extrema with record and pair
counts. The checker separately expands all bits, checks coverage
and disjointness, and verifies the generated files. No timeouts
enter this proof.

The publication checkout advanced to
4bfeeca051a18d461cc7260de663c5d4e6df7133 during verification.
The H37 correction there includes separate bare continuations.
Its private option enumeration used here is unchanged. Neither the
H34 corrections nor the updated H37 tables change our input.
