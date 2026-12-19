# Exclusion of reduced H = 38

**Theorem.** In the completed reduced noncolourable order-67 branch,
H = 38 is impossible. Each individual witness would need at least
130 edges. On the remaining profiles the host admits at most 129
induced marked edges on the 29 lows. Since M ≤ U ≤ I these bounds
contradict each other.

This is a computer-assisted exclusion outside Lean. It is conditional
on the earlier graph lemmas and projection. It concerns the reduced
H, with no conclusion here about the original H₀ or any other H.

## Replay and inputs

From the repository root in an LF checkout with Python 3.11+, GNU
C++17 and assertions enabled, run

    python3 -B order67_unified_interval/by_high/H38/spanning/Replay.py

This regenerates the local catalogues in temporary storage, checks
both witness sizes and all five integer host prices, and audits the
disjoint partition back through Round 17. Alternatively append a
directory containing the two digest-checked files seeds and catalogue.
Add --emit only to rewrite the four ledger files. Verification needs
no numerical solver. For the earlier H38 deductions run, in order,

    python3 -B order67_unified_interval/by_high/H38/Check.py
    python3 -B order67_unified_interval/by_high/H38/overlap/Replay.py

The latter includes active28, the prescription boundary, short links,
exterior ceilings and earlier individual and host prices. Keep the
[earlier dependency ledger](../README.md), including the minimum
critical order and the order-27 bound. The [Round 17 snapshot](../../H39/Round17.csv.gz)
from 1a9cb153674c52b2dcffd1f548fa3be8e15a7915 has SHA-256
306697cf17ff448cacfc17aded7ed00839643169dd35890c640f5e6d0bcdb0d6.
Replay uses the identical H39 copy if the historical directory is absent.
The present step started at 8e88589913fe88fc87013ce4a719b8d18fe096fb.
The concurrent [light-triangle theorem](../../../critical_transfer/triangle_extension/README.md)
at 12a76f57d661d9a94d01a01b099c00a2187ccb22 would discard the
two-off-path-light exception below. We retain that exception in the
enumeration, so this theorem is an independent check. The subsequent
H37 publication cd5c6221a9749dd125c46587ccee50c2b065a12f leaves
the input files and the imported Stars and Contact arguments unchanged.

Use the [overlap checkpoint](../overlap/README.md) published at
51113160c0a31608be0606ff070cafdda3dfa9e8. The SHA-256 digests for
[After.csv.gz](../overlap/After.csv.gz) and [Placements.csv.gz](../overlap/Placements.csv.gz)
are respectively

    226f7ab1e66640117e98f7674c33530102aaff71bbadbeb2d8b6c5d9be80298e
    6f02b185a293b81327f8293dc25e47a88e4dbce69cc66ba052711bc3b3fbfc75

## From the saturated endpoint to all witnesses

The host is K₄-free, has maximum degree 13, no safe fourteen,
diameter at most two and no nonempty partial signing, as in
[MiddleAudit](../../../integration/MiddleAudit.md). Bare edges lie in no
triangle. Safe sets contain neither bare edges nor triangles. High
vertices have bare degree at least six. Keep all markings inherited
under deletion. A witness Q is edge-minimal among inherited marked
graphs with no red/blue colouring avoiding monochromatic triangles,
and is taken without isolates.

All 29 lows are active. By the overlap checkpoint every Q spans them
and has M ≥ 128. The union has U = 116+E/2 edges, the induced marked
graph I = 116+e/2, with 128 ≤ U ≤ I ≤ 131 and j=1. These three graphs
can differ. Every single active deletion hits every witness.

At the first key (38,29,24,24,24,1), X runs from 91 to 113. There is
no degree slack and no marked cut. The placement table forces m=0,
so all 38 highs are pure. All lows have degree 13. Here M=U=I=128
and the entire induced graph is critical. The stronger argument in
[Witness.md](Witness.md) uses only the individual Q, its colourable
38-vertex exterior and the common host assumptions. It covers this
endpoint and every other placement at M=128 or 129.

In brief, [forced paths](Paths.md) bound the light vertices outside
each prescription. Several starts that delete a whole link have
failures on one common remainder. At an eight-root all eight starts
cannot do so, by the degree deficit and a simultaneous count of
prescribed positions. A neighbour forced to survive a start must
also pass a reverse link test. Charging these obligations at both
ends yields a score sum at least 42,000 by ordinary triangle rank,
while all local upper bounds are strictly negative. This proves
**M ≥ 130**. The argument transfers to an individual order-29 witness
with the same exterior, host and lower-floor hypotheses.

## Host test at I = 130 and 131

It remains to exclude e=28,30. For each live bit join all placements
on e,D,X. Use m for the number of mixed highs, T for their total
marked degree, c for the marked cut out of A, u=D−e−c for total
active degree slack and X for pure excess. Let C consist of A and
the mixed highs, n=29+m, and Y be the remaining 38−m pure highs.
Only C carries marked edges. Write b,h for bare and marked degrees,
R for bare neighbours in C and w=2b+h. Put W=Σw and W_C=Σ_C w.
The placement bounds from the checkpoint are

    W_C ≤ 522−D−u+26m−T,
    W ≤ 1206−D−u+8m−T+2X,    W ≡ e+c+T (mod 4).

Only 65 distinct placements need testing. In the pure case there
are 46 at e=28 and 18 at e=30. The only other placement has e=28,
D=33, X=101, m=1 and c=T=5. Let B₀ count **all** bare edges in C.
The [H38 Hall bound](../Hall38.md) gives
2008 B_A ≤ 58340−1220e−812u−10c, so B_A ≤ 14 already at e≥24.
Each mixed high has marked degree at least five. Thus we can
start with the upper bound B=14+8m on B₀.

### Common incidence table

[Host.py](Host.py) starts with the balances and restoration rows of
[System](../../../inactive_recurrence/round5/README.md) at H=38, r=0.
Use vertex counts of types (A or M,b,h,R) in C and (d,p) in Y,
where M is the mixed class tag, d is pure degree and p counts
neighbours in C. The edge columns count each Y–C or Y–Y edge
once by the same endpoint types, including both ends on the
diagonal. Exhaust every slot in these types. The active totals
of h−8, 5−b and 13−b−h are e+c, D and u. The mixed total of h
is T and the pure total of (d−9)₊ is X. The row B has sum −2B₀.
The code's parameter U in the host table is a **width cap** Wcap.
V denotes the upper bound on W_C. Each is maximised separately
over the placements of a price.

Use the doubled contact floor of MiddleAudit, with eight guaranteed
critical spokes at each active. Retain the raw, low-anchor, clipping,
zero and three-zero bounds of System and [Stars](../../H37/Stars.md).
For clarity, if y is pure then F=N(y) is independent. A user is a
vertex of C outside F. Write b′,h′ for its bare and marked hits in F.
Use the same incidences in all tests. Let δ=Σ(2−b′)₊ and
τ=Σ(b′+h′−2)₊. Then

    Σ b′ + δ ≥ 2(n−p),    τ ≥ Σ h′−δ,    τ ≥ Σ(b′+h′)−2(n−p).

Here Σ b′ counts R at positive anchors and the positive neighbour
counts at pure anchors. Σ h′ counts marked degrees at positive anchors.
The cost variable is 2τ. The imported deficit bounds are the minimum
of 2(n−p), n−p plus the zero cap and, for d=10 through 13, respectively
51,37,25+[m>0],13. Degree d≥10 allows at most 17−d low anchors.
The raw floor on Σ_F(b−1) is 61,73,82,99+γ at these same degrees
with γ from (0,0,1,3,3) at max(0,p−m). These depend only on the
reduced host and actual anchor types.

Use the [orientation bound](../../H37/Contact.md) and link matching
of Stars. At a positive middle with marked link size L deduct the
maximum of 2L and the following loss. Take 4h−8 on A, 4h−10 on
mixed highs, capped at 2⌈3h/2⌉ for h≤10. The global angle row
sums the following quantities over the indicated types.

* On C take 2R(b−1)+h(w−1) less this maximum and the doubled floor.
* On Y take 2p(d−1)−2τ.

The sum is nonnegative by counting orientations from C. The angle
row has its own path count. This step uses no marked-position
reimbursement or bare-spoke collision allowance. The link bounds
are h ≤ L ≤ ⌊(h−1)²/4⌋+1 with L≥10 on A. Match the sums of L over
the pure slots of each positive type. Endpoints and the kink in
the loss suffice by interpolation. The sum of 2L−3h is nonnegative
by rank.

Independently for each positive start, follow the
[H36 local argument](../../H36/README.md). Bare middles in C give
at most 8R+6 min(m,R) and pure middles give 2(d−1) each. Marked
middles supply at most 17h+3 min(m,h−k) before deducting 2L
triangle closures, with k=8 on A and zero elsewhere. Indeed a
low has w≤18, a mixed high w≤21. Require the result to meet
the doubled floor.

At an active with h=8,9 deduct a further 4,1 respectively. A
critical neighbour of Q-degree q has w≤26−q by the degree cap,
saving at least q−8 against the low allowance. The 393 eight-seeds
and 6,198 nine-seeds have minimum sum of heavy and compulsory
large counts 4 and 1, verified directly by Replay. A root with h=9
could have Q-degree eight, which only increases the saving. Use the
unfiltered [seed lemma](../../../critical_transfer/round3/Cascade.md)
here. This does not require the 129-edge screen. The degree-thirteen
argument of Witness still works up to M=131 since 131−68<67.

### Users missing every pure anchor

By diameter every user sees F. Order the p positive anchors and
assign each user missing the d−p pure anchors to the last positive
anchor it sees. Class i is a safe subset of its anchor's neighbourhood
and misses the pure and later anchors. These can all be added, giving
size at most 13−d+i. Thus at most

    P = p(27−2d+p)/2

users miss the pure anchors. This is the diameter argument of the
H36 terminal comparisons. Require total hits at least n−p and at
least n−p−P hits from pure anchors. At d=11,12 let z count users
with no bare hit (zeros), and i,j count users with a single bare
hit at a pure, respectively positive, anchor. In particular **z+j≤P**
because all edges at a pure anchor are bare. Use δ=2z+i+j,
z+i+j≤n−p and j≤Σ min(R,14−d) over positive anchors. Each group
of singles at one anchor is independent and has size at most 14−d.
Thus k=(i−(d−p))₊+(j−p)₊ is a lower bound for the number of singles
beyond the first in their groups.

A conflict is a bare pair or a pair completing a triangle at any
anchor. Total conflicts cost at most B+Σ(L−R) over the positive
anchors, since the R edges touching F are unavailable. Conflicts
between zeros and singles cost at most B+(13−d)(Σ h−z).
Indeed each zero needs a marked hit. For a single at most 13−d
zeros can witness conflicts on any one of its marked hits. Those
zeros form an independent set in that anchor's neighbourhood,
so could all join F.

At twelve use the [private-group proof](../../../inactive_recurrence/round5/README.md).
There are at least k doubles. The two costs are at least
binom(z+k,2) and zk. Retain the three-zero charges and the
[fund bound](../../H37/Stars.md) h+R≥k+z+1 on each zero. With
z=3 the zeros form a triangle needing three distinct positive
anchors. The occurrence bounds count only pure roots away from
the given vertex and hence use at most |Y|−(b−R) occurrences.
In particular z>0 forces k+z≤12.

### A stricter conflict count at eleven

On the z zeros form the graph of conflicts. Every conflict-free
triple must span an ambient triangle, since otherwise it extends
F to a safe fourteen. The complement is therefore K₄-free. Also,
the nonconflicting partners of each zero form an ambient clique,
so there are at most three. The number of conflicts on zeros is
at least

    max { binom(z,2)−⌊z²/3⌋, ⌈z(z−4)/2⌉ }.

A conflict triangle is an ambient triangle. Its three pairs have
marked edges, so each requires a witnessing positive anchor.
The witnesses are distinct by K₄-freeness. For p≤2 no conflict
triangle is possible. No independent triple is possible either,
since its ambient triangle would have two vertices sharing a
positive anchor by diameter. Hence z≤5 by R(3,3)=6.

For p=3, suppose z=8. Each conflict degree is at least four. Every
conflict xy belongs to a conflict triangle. Otherwise three further
conflict neighbours of x would all miss y in the conflict graph,
hence would form an ambient clique and together with x a K₄.
Every zero thus lies in a conflict triangle and sees exactly two
positive anchors. It must miss the third, which witnesses the
opposite pair. The three vertices of each such triangle miss
different anchors. Two zeros missing the same anchor cannot be
adjacent even in the host, since an ambient edge would be a conflict
and belong to such a triangle. Thus each of the three classes has
size at most two, impossible. This gives z≤7, in addition to the
general cap eight. At p=0 there are no zeros.

Let n₂,n₃ count doubles and triples. Put

    a₃=(i−2(d−p))₊+(j−2p)₊,    u₀=(z−3)₊.

Then n₂+2n₃≥k, n₃≥a₃ and 2a₃≤k. By [High](../../../inactive_recurrence/round5/High.md)
each double needs u₀ conflicts with zeros. Each triple needs at
least 2u₀ and at least z, since a triple and any nonconflicting
zero could replace one anchor. Thus the mixed cost is at least

    k u₀ + a₃ max(0,z−2u₀).

Add this to the zero cost. Between groups add a further
a₃ max(0,k−a₃−1). Indeed triples versus doubles need one conflict
and pairs of triples two, for at least n₃(n₂+n₃−1). For n₃≤k/2 use
n₃(k−n₃−1), nondecreasing on integers through ⌊k/2⌋. Above k/2
use n₃(n₃−1). These charges use disjoint pairs. The same z,i,j
must meet all tests.

### Comparisons after deleting a pure closed neighbourhood

Use the [terminal bound](../../H36/README.md) at β=0,100,175,270.
For one triangle-free comparison of order N with independence
number at most twelve, k remaining vertices in C, e′ edges and
C-degree sum D′, it gives

    1000 e′ + β D′ ≥ tangent(N,k,β).

The function in [Terminal.py](../../H36/Terminal.py) uses the imported
T₁₂ edge table and the summed neighbourhood bounds from T₁₁.
For each degree i≤12 set f(i)=2(i²+T₁₁(N−1−i))−Ni, ignoring
impossible orders above 58. The sum of f over the vertices is at
most zero. For each positive trial slope v take the minima of
1000 f(i)+(1000+2β)vi and 1000 f(i)+1000vi on C and outside C
respectively. The k and N−k weighted sum divided by 2v and rounded
down gives a lower bound. Use the maximum with 1000 T₁₂(N).
The pure comparisons here have 52≤N≤60.

Delete y and F. If F meets A, every witness is hit. If it misses A,
one further deletion suffices and we may choose a vertex of Q-degree
at least nine since M>4·29. All its Q edges were still present. Thus
this additional deletion costs at least 18 in each of W and W_C.
After reaching a good colouring form two comparison graphs, each
using the bare edges and one marked colour. They are triangle-free.
An independent set is safe and y can be added, so its size is at
most twelve. The two edge counts sum to half the surviving W, and
their two C-degree sums to the surviving W_C.

Immediately after deleting y and F, the widths are

    W′ = W−2 Σ_F w,
    W′_C = W_C−2 Σ_{F∩C}(b+h+R)−2 Σ_{F∩Y}p.

These identities use independence of F. Summing both comparisons
and doubling yields

    1000 W′ + 2β W′_C ≥ 4 tangent(66−d−i,n−p−i,β) + i(18000+36β),

for the actual i=0 or 1 further deletions. Let D₀ be the direct
right side for i=0. Use L₀=D₀ if p>m, and otherwise allow the
minimum of both right sides. Charge also ⌊(D₀−L₀)/p⌋ for each
active anchor when p>0. If any is present the direct bound holds,
and their total charge cannot exceed D₀−L₀.

Sum over all y using the actual widths in each sum row. Separately
sum by (d,p), replacing W,W_C by the corresponding upper bounds
in each root row. Every row uses the same incidences, without
assuming identical colourings on different residuals.

## Exact arithmetic and residual

[Prices.json.gz](Prices.json.gz) lists (e,m,chain). Each chain entry
is the input cap B, next cap, and an integer vector of (row key,price)
pairs. Array keys become tuples recursively, missing prices are zero.
The solver was used only for discovery. With S=10¹³, for each column
f and price λ, the checker computes the exact minimum l, capped above
at zero, of

    λ·f + S f[B].

Prices on lower bounds are nonpositive. Equality prices are free.
For a real host the weighted sum of priced columns is at most λ·r
for its right side r. The sum of the B entries is −2B₀. Total
column mass is at most 20,000, since there are 67 vertices, at most
435 edges, at most 38 private choices and at most 2·38·13² clipping
units. Interpolation preserves mass. Hence

    2S B₀ ≤ max_r λ·r − 20000 l.

Round down after dividing by 2S and repeat at the new integer cap.
[Bounds.csv](Bounds.csv) records both width caps, placement and
column counts, l, this adjusted numerator and the new cap. A negative
cap proves infeasibility. [Scalar.py](Scalar.py) independently
recomputes the costs from the degree formulas and imported floors,
enumerating all intermediate link sizes. Both implementations give
identical minima for every price.

| e | m | Placements | Wcap | Vcap | Successive B bounds |
|---:|---:|---:|---:|---:|---|
| 28 | 0 | 46 | 1400 | 494 | 14 → 6 → 2 → −2295 |
| 28 | 1 | 1 | 1378 | 510 | 22 → −37621 |
| 30 | 0 | 18 | 1394 | 492 | 14 → −1790 |

[Removed.csv.gz](Removed.csv.gz) gives decimal masks keyed by
(H,a,E,D,e,j) and certificate ID. LINK128 and LINK129 remove
all keys at U=128 and 129 by the individual witness bound, taking
359 and 177 bits respectively. HOST28 and HOST30 refer to induced
excess e on the remaining keys, taking 47 and 36 bits. A placement
can occur in multiple records. Every stage checks positive disjoint
submasks and equality with the next table. Xmin and Xmax are actual
extrema, near is bits 67 through 80 shifted down by 67.

| Checkpoint | (H,a,E,D) | (H,a,E) | Records | Record/X |
|---|---:|---:|---:|---:|
| Round 17 | 508 | 30 | 2,993 | 31,072 |
| H38 initial | 216 | 15 | 714 | 6,100 |
| active28 | 152 | 10 | 574 | 5,319 |
| overlap | 30 | 4 | 55 | 619 |
| U ≥ 130 | 7 | 2 | 9 | 83 |
| Final | 0 | 0 | 0 | 0 |

There is no surviving (a,U,I,j) group, unresolved bit or timeout.
[After.csv.gz](After.csv.gz) and [Groups.csv](Groups.csv) retain
their headers. The earlier residuals are intermediate checkpoints.
