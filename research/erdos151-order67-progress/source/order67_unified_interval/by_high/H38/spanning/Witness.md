# A spanning 29-vertex witness needs at least 130 edges

Take one edge-minimal noncolourable marked witness Q in the
[reduced H=38 setting](../overlap/README.md). Assume order 29.
Then **M = e(Q) ≥ 130**, independently of any surplus edges of the union
or induced graph. Markings are inherited throughout. The argument
uses computer-assisted lemmas and exact enumeration outside Lean.

Run `python3 -B Witness.py` in this directory with assertions enabled.
Optionally append the absolute path of the directory containing the
two hash-checked inputs. The previous [replay](../overlap/Replay.py)
supplies the imported 128-edge floor, the exterior caps, the
63-edge prescription boundary and the short-link check. The new replay
checks the stronger path calculation and the local certificates.
The separate 128-edge path calculation in [Paths](Paths.md) can be
omitted since the 129-edge argument covers both sizes.

## Setup

Suppose 128 ≤ M ≤ 129. Write d for the degree of a root x in Q,
H for its link, t for e(H), w for degree minus eight and s for the
sum of w over H. A light has degree eight, a heavy degree at least
nine, and a large vertex degree at least ten. All these are internal
to Q. Each edge has codegree at least two by restoration and at
most d−4 by the [independence bound](../../../critical_transfer/round4/Path20.md)
at either endpoint. Every link is strong, meaning at least eight
positions with at least two uncut edges under every cut.

All vertices of Q are low, so its 38-vertex exterior consists of
highs and admits a good colouring of its inherited markings by
the minimum degree eight of every minimal obstruction. Use the
[order-29 caps](../../H36/Star.md#order-29-needs-at-least-128-edges)
19,19,18,18,10,2 on s in degrees eight through thirteen. The
same degree-thirteen exclusion applies. At least eleven of its
neighbours are light. The component argument there produces a
start removing x and all those lights. Even counting just eleven
lights with x costs at least 13+7·11−22=68 edges, leaving at most
61 edges. There are at most 17 vertices left and at most seven
prescribed positions, since every neighbour at this root has
degree at most ten and sees at least two link neighbours. This
contradicts the [67-edge bound](../overlap/Step126.md#prescription-bounds).
Thus all degrees in Q lie between eight and twelve. At d=8,9
impose [the path tests](Paths.md#129-edges) with upper budget 129
even if M=128. In particular, two off-path lights must form an
edge at an eight-root. Mark as large the positions outside both the path
and the omitted light set if they see an omitted light. Do this also
for one off-path light.

## Starts and reverse implications

For v in H let g(v) be its neighbours in H and Xᵥ its neighbours
outside the closed star. Prescribing blue on the edges within Xᵥ in
Q−v fails. Indeed blue spokes to g(v) and red spokes elsewhere
would restore v since g(v) is independent and x misses Xᵥ. Fix one
induced failure minimal subject to retaining Xᵥ. Its unprescribed
positions have strong links by restoration. In particular this
applies to x and every position in H that survives.

A start is a position v for which x must disappear. If d=8 all
positions are starts. At nine the centre could survive only with
all other eight positions and a strong remaining link. No such
position may have dropped below eight. Among positions forced down
to degree eight, each has at most three neighbours in the remaining
link and at most one among the other forced eights. This uses the
[two-star and diamond restorations](../../../critical_transfer/round3/Path19.md)
with all tested stars unprescribed, as in [Span](../../H39/Span.md).
The checker treats a violation as a start.

For a start v, initialise zᵥ with v and add i whenever at least
w(i) of its neighbours in H are in zᵥ, since i also loses x.
For any such forced set z containing v define

    R(z) = Q minus x and z,
    E(z) = 129 − d − Σ_{i in z}(7+w(i)) + e(z).

This is an upper bound on the edge count of R(z). The induced
graph contains the failure and still fails its prescription.
Every z must satisfy

    E(z) ≥ 67,
    28−|z|−(7+w(v)−|g(v) ∩ z|) ≥ 11.

The first bound uses [Step126](../overlap/Step126.md#prescription-bounds)
for |z|≥5, when at most 23 vertices remain and |Xᵥ|≤9. For
|z|≤4 the loss is at most 11+4·11=55 at the tested roots,
so the upper budget satisfies this constraint automatically.
The second bound follows by enlarging the prescription to all
surviving neighbours of v. This gives at most eleven triangle-free
positions and requires at least eleven other vertices by the
[ten-position extension](../../../critical_transfer/round3/Local.md).

**Reverse implication.** Suppose i and j are starts, g(j) is contained
in zᵢ and j is outside zᵢ. If j survives the failure for i then
its strong link lies in Xⱼ, as all of g(j) and x have disappeared.
Thus Xⱼ spans at least ten edges by the
[short-link test](../../H39/Step125.md). For |zⱼ|≥5 the
[63-edge prescription boundary](../../H39/Boundary63.md) forces
E(zⱼ)≥73. When this fails, j is missing in the failure for i.
Add it to zᵢ and close under the degree rule. Iterate to stability
at the small roots. This argument uses separate failures in one
fixed Q. No union of omitted sets from distinct starts is required.

Finally at a small root, try adding one further position j to
zᵥ and close under the degree rule. Failure of either displayed
inequality forces j to survive v. Count one **demand** at x toward
j if this happens for any start. An available **supply** at j
requires a strong link there after deleting x and all common
lights. These lights are positions of H, hence unprescribed, and
lose x. At degree nine apply also the preceding forced-light tests,
now treating only common neighbours as guaranteed unprescribed.
All other positions may be protected. Thus a demand always has a
reverse supply.

## The remainder common to full closures

Let J be the starts with zᵥ equal to H. Each such start has a failed
prescription on the same R outside the closed star. For J nonempty
write E=129−8d−s+t, so 67≤e(R)≤E. Every vertex of R has positive
degree there, since otherwise in a colouring after its deletion
it could copy the spokes of x.

Successively remove vertices of current degree at most three, at
cost f edges for k removed vertices. These removals preserve every
failure after shrinking the corresponding prescription. Indeed
a prescribed vertex has independent prescribed neighbours, and
its triangle-free link on at most three positions has a bipartition
placing them together. Use blue spokes to that part. Unprescribed
vertices of degree below eight are always restorable. After any
such deletions the 67-edge bound still applies, giving f≤E−67.

Each remaining degree-four vertex is removable for a start unless
it is prescribed with a four-position path as its link and both
endpoints prescribed. This is the only way the bipartition argument
can fail. The starts blocking this removal are independent in H.
Two adjacent starts seeing the vertex and one fixed path endpoint
would give a four-clique.

**Eight complete starts at d=8 are impossible.** Here t−s≤6,
checked on every remaining seed using even the minimum weights of
the forced marks. Thus E≤71, f≤4 and the original degree deficit
8·20−2e(R) is at least 18.

* If k=0, no degree five through seven is possible. Such a vertex
  misses at least one start by the Q-degree ceiling twelve and
  removing it would cost more than four. Each degree-four vertex
  is removable for at least four starts since the independence
  number of H is at most four. No start allows two such removals
  as the two vertices together cost at least seven edges. A valid
  bipartition restricts after another removal and restorations can
  be performed in reverse order. Thus at most two degree-four
  vertices occur, insufficient for deficit 18.
* If k>0 then f≥1. The remaining budget is at most three, so even
  one degree four through seven is impossible by the same restoration
  arguments. Consequently 8k≥18+2f, so k≥3. The removed vertices
  receive at least 8k−2f≥16 contacts from H. Each remaining
  prescription needs at least four vertices. Indeed the remaining
  order is at most 17, and at most three prescribed vertices would
  induce at most one edge or a path. The first case permits colour
  interchange and the second is excluded by path extension through
  eighteen. Hence Σ|Xᵥ|≥16+8·4=48. But Σ|Xᵥ|=56+s−2t≤44 since
  t≥10 and E≥67 implies t−s≥2.

**Smaller J at d=8,9.** When B=E−67≤2 the removed vertices are
independent. An adjacent pair would have original R-degrees summing
to at most three, so for Q-degrees p≤q they would share at least
p+q−3−d positions of H. This exceeds p−4 when q≥9, and at p=q=8
gives at least four against the light-light maximum three.
Hence k≤f≤B. After the removals every remaining vertex of degree
below eight must be prescribed for every start in J since a further
removal costs at least four. Its degree is at least r=5 if J spans
an edge, and at least r=4 otherwise. There are at most K=min |Xᵥ|
such vertices over v in J, with K reset to zero if r+|J|>12 by
the Q-degree ceiling. We therefore require

    8(28−d)−2E−6B ≤ K(8−r),

since removing the k vertices reduces the deficit by 8k−2f≤6B.

## Larger roots

At d=10,11 enumerate each catalogue link and each mask L of light
positions of link degree at most four. Put B=H minus L, q=|B| and
F the positions of link degree above five, necessarily large. Use
the [retained subset argument](../../H39/Step124.md#bounding-large-root-scores)
with 28−|z| positions in R(z), loss budget 62 and cap 18 for both
root degrees. For clarity, first mark as starts those v where
dropping v and propagating losses of adjacent lights destroys
strength at the root. For each start consider every possible retained
subset U of B missing v. Set z=H minus U. A retained i has
cᵢ neighbours in z and needs w(i)≥1+max(cᵢ,[i in F]), so cᵢ≤3.
The lost weight in z is at least q−|U|+|F ∩ z|. Require both
the edge and order inequalities above using these lower bounds
and w(v)≥[v in B]+[v in F]. Require the total weight to fit 18.
If U is empty and v is a light with link degree four then its
prescription has size three on at most eighteen remaining vertices,
impossible by the same path extension. This last test is important
at ten.

For such U at least the positions of F and the retained positions
with cᵢ>0 are large. Minimise this number separately per start,
then take the maximum of these minima and |F|, giving a lower
bound f on the number of large positions. Require f≤q and f+q≤18.
At most q−f positions can be nines. Their supplies are bounded
by the smaller of q−f and the number of available positions in
B outside F. The checker may accept a strictly negative score
bound early using f=|F| or allowing every supply.

## Integer prices

For a vertex start with A−Bw+C(2t−3d), where A=898000, B=1000000,
C=13345, and each unspecified coefficient in [Price.txt](Price.txt)
is zero. For the triangle count T in Q, ordinary triangle rank gives
T≥M. Thus the initial sum is at least

    29A−26B+6C(T−M) ≥ 42000.

Each file line gives four key entries followed by an integer value.
Keys beginning −1,−2,−3 supply A,B,C. Apply the following transfers.

* At an eight–nine edge write h=Σ 16^w over its common neighbours.
  Add (0,1,h,0) at the eight and subtract at the nine. Subtract
  (6,h,0,1) for demand at the eight and add it for supply at the nine.
* At an edge from 8+a with a=0 or 1 to 8+b with b=2,3,4 subtract
  (a,b,0,1) at the small end and add at the large end. Similarly
  use (a,b,1,1) for demand at the small end and supply at the large.
* For a=0 also subtract (−4,b,0,0) per common neighbour and
  (−4,b,1,0) per common light at the eight. Add the same amounts
  at the large end.

The signed terms cancel. Demand prices are nonnegative and supply
covers demand. Nonnegative rates on nines at large vertices allow
using upper counts. Twelve is immediate. Its initial score before
the 2t term is A−4B−36C. Distribute C per incidence in the link.
At a light the term cancels against (−4,4,0,0), leaving at most
285804+9540. At a nine one gets at most 228617+5C and at any
other position at most 8C by codegree. The resulting upper bound
is −38292.

[Small.cpp](Small.cpp) and [Large.cpp](Large.cpp) use direct
integer enumeration. [Witness.py](Witness.py) checks the two
input digests, path screen, all signs, degree twelve and the
expected results. Every coefficient has absolute value below
10⁷, so the scores with at most eleven positions and at most
seven common neighbours per position are safely within 64 bits.
A negative bound before any demand test suffices.

| Degree | Assignments or masks | Maximum checked score or bound |
|---:|---:|---:|
| 8 | 654305 | −27 |
| 9 | 11343364 | −8 |
| 10 | 739200 | −60 |
| 11 | 18925696 | −29 |
| 12 | analytic | −38292 |

The maxima need not be attained by actual vertices. All are
strictly negative, contradicting the aggregate lower bound.
Numerical discovery used compressed rows and linear optimisation.
Verification uses the integer prices and the original link data
without the discovery tables or solver.
