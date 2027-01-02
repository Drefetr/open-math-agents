# Returning both tips of a diamond

A selected spine can pay for its pivot and an exterior tip
together. There is a smaller-cap test on the conflicts between
these exchanges. It permits arbitrary graphs of triangles among
the exterior tips. Only triangles meeting a compulsory pair
need to be charged. On an entirely marked family with disjoint
diamonds and no edges among exterior tips, the compulsory pairs
can encode **any graph**, with an exact formula for the cap.

## 1. Comparing at the actual deficit

In a four-clique-free graph $G$ of safe cap $C$, open an
independent pool $P$ of $p$ pivots, optionally deleting also
$Y$ disjoint from it. Let $H=G-(P\cup Y)$ and take any
intrinsic maximum $T$ in $H$. Put $d=C-|T|$. Original safety
excludes bare edges and triangles, using all tips in $G$.
The induced deletion implies $T$ is originally safe.

At a least failure $n=|G|>M(C)$, the triangle-free Ramsey order
$M$ bounds every smaller cap. Thus, for $0<d<C$,
$$
 p+|Y|\ge n-M(C-d)\ge M(d)+1 .                                \tag{1}
$$
The second bound uses disjoint union. We will upper-bound a
number of recoverable positions by $M(d)$ using a graph at
the **other** cap $d$. This does not identify either graph
with a Ramsey extremizer. Take $M(0)=0$. The upper bound
below applies at $d=0$ too.

## 2. One common comparison for many exchanges

Use disjoint nonempty sets $B_i$ of points outside $T$ and
sets $D_i\subseteq T$ of payments. Require
$$
 (T-D_i)\cup B_i\text{ originally safe},\qquad
                 w_i=|B_i|-|D_i|>0 .
$$
For any set of positions, take the union of their additions
and pay the union of their omissions. This gains at least
the sum of the weights whenever safe.

Here are the positions used below. A free pivot returns by
itself at weight one. An edge $ab$ in $T$ with pivot tip $x$
has a tip $z$ in $H-T$ by intrinsic safety. These two tips
are nonadjacent by four-clique exclusion. If all blockers
on $T$ of both $x$ and $z$ contain $a$, dropping $a$ pays
for both, gaining one. The same test works with $b$. Blockers
are original bare-neighbour singletons or edges of the link
with both ends selected. In particular, a newly bare contact
of $z$ in $H$ need not obstruct its return in $G$.

Assign each participating blocked pivot to one such $z$
with one such payment. Combine **all** those assigned to the
same $z$ into a single position consisting of the tip and
its pivots. Its payment is the set of distinct assigned
points. Every assigned point hits all blockers of $z$, so
there are at most two, by looking at any one of its spines.
The position is valid by independence of the pivots and
nonadjacency to $z$. For $r$ assigned pivots, its weight
is $r$ or $r-1$, losing one only for two distinct payments.
Write $u$ for the number of pivots neither free nor assigned
and $v$ for the number of two-payment positions. With every
free pivot included the weight is
$$
                          W=p-u-v.                             \tag{2}
$$

There is a local witness for a failed assignment. If a
blocked pivot has no bare blocker on $T$, take any of its
spines and any surviving tip there. Unless the joint move
works, their combined blocker lists have empty intersection.
Two blockers in the combined lists are disjoint, since
pairwise intersecting singletons and pairs with empty total
intersection require a triangle in $T$. This applies to
each actual choice of spine and tip.

## 3. The price of interference

For the positions in (2) draw a graph $F$, initially keeping
the graph induced by the exterior tips $z$ on their positions.
Free positions initially have no edges. For every original
forbidden clique in $T\cup\bigcup_i B_i$, take the set $I$
of positions it meets. Ignore it if one of those positions
already pays a point of the clique, or if it consists of three
exterior tips. In all other cases $|I|\ge2$ by safety of $T$
and individual validity. Choose any pair of $I$, add its edge
if missing and designate the edge compulsory even if already
present. Use the choices simultaneously. In particular edges
between pivot and foreign tip do not require payment unless
an actual forbidden clique calls for it.

Call a triangle of $F$ charged if it contains a compulsory
edge. Let $Z$ be **any** set of positions meeting every
charged triangle. Then for $d<C$,
$$
              W-w(Z)\ \le\ M(d).                              \tag{3}
$$

Indeed in $F-Z$ every surviving compulsory edge is bare.
A four-clique would have no compulsory edge and hence be a
four-clique among original tips. Every intrinsically safe
selection here makes a valid simultaneous exchange. A
surviving forbidden clique in the result could not have
been paid by any of its own positions. Three exterior tips
would still be a triangle and every other violation would
contain a designated bare pair. Thus the weight of every
safe selection is at most $d$. Replace each position by
$w_i$ independent twins, completely joining classes across
edges. This preserves four-clique exclusion, and the projection
of a safe set is safe since every bare pair stays bare and
triangles lift. Smaller-cap comparison gives (3), with the
zero case immediate.

**Funded test.** With $Y$ empty and $P$ nonempty, a least
failure must satisfy
$$
                    u+v+w(Z)\ge p-M(d)>0                       \tag{4}
$$
for every assignment and projection above, provided $T$
is nonempty. For $d=0$ use (3) directly. Thus assigning
all pivots at full weight with no charged triangle suffices
for a contradiction. At arbitrary order under the comparison
through the actual deficit, (3) gives the cap drop
$C-s(H)\ge\min\{j:M(j)\ge W-w(Z)\}$.
In particular a full-weight certificate pays for the whole
opening by disjoint Ramsey recovery, and (1) rules out even
an order tie at a least failure. With additional deletion
use $p+|Y|$ in (1), retaining $p$ in (2).

For a physical obstruction expand the positions into twins
before covering the charged triangles. A cover there must
empty a whole class on every charged triangle, since all
choices of representatives lift. Thus a maximal disjoint
packing has at least $(p-u-v-M(d))/3$ charged triangles in
the expansion. At unit weights their positions really are
disjoint. The points of $T$ witnessing compulsory pairs can
repeat.

## 4. The mixed obstruction can be arbitrary

Let $F_0$ be any simple graph on $m$ indices and orient each
edge once. At index $i$ put a diamond with spine $a_i b_i$
and tips $p_i,z_i$. For each arc $i\to j$ put the triangle
$p_i z_j c_{ij}$ on a fresh point $c_{ij}$. Use only these
edges. All edges are marked. There is no four-clique: each
fresh point has degree two, each spine endpoint has two
nonadjacent tips among its three neighbours, and the tips
alone induce a bipartite graph.

Open $P=\{p_i\}$ and put $e=|E(F_0)|$. The remaining local
triangles allow two points each, and all $e$ fresh points
can be taken with the spines. Thus $T$ consisting of the
spines and fresh points is an intrinsic maximum of order
$2m+e$. Each pivot and its own exterior tip can replace
$a_i$ together. There are no other tips on their spine.
The compulsory graph of these unit positions is exactly
$F_0$, with every edge witnessed on the **same** $T$.
The tips $z_i$ are independent.

The exact original cap is
$$
                     C=2m+e+\alpha(F_0).                       \tag{5}
$$
For an independent index set take three points at each of
its diamonds (both tips and one endpoint), both endpoints
elsewhere, and all fresh points. Conversely let $S$ index
the diamonds contributing three points of any safe set.
Each uses both tips, so every edge inside $S$ costs its own
fresh point. The excess is at most
$|S|-e(F_0[S])\le\alpha(F_0)$ by dropping one endpoint per
edge. This also bounds returns allowed to rearrange the
whole selection.

Thus complete $F_0$ has arbitrarily many disjoint individual
gains but total gain one. For triangle-free $F_0$ the full
Ramsey test always works. Taking $F_0$ extremal at rank $d$
makes (3) exact. These controls have many low-degree vertices
and lie below first-failure order. They isolate the need to
control mixed contacts even when exterior tips have no mutual
edges. No existence of a full assignment is assumed from
[CommonTipPacking](CommonTipPacking.md).

## 5. A first-failure pool excludes sparse mixed interference alone

For every fixed $\delta>0$ and sufficiently large $C$, in
any prescribed region of order at least $\delta n$ one can
choose an independent pool $P$ of size
$p=\Theta_\delta(C/\log C)$ such that
$$
             |N_G(z)\cap P|\le L=\lceil 4\log C\rceil
                          \quad(z\in V(G)).
$$
Here we use only the [Ramsey growth estimate](RankLoss.md)
and the order and degree bounds in CommonTipPacking, with
**no** preliminary peeling. Indeed sample the region at
rate $1/(4C)$. For each vertex the probability of at least
$L$ sampled neighbours is at most $(e/(4L))^L$. Sum over
$n=O(C^2)$ vertices. For sample mean $\mu$, with probability
tending to one the sample size exceeds $\mu/2$, and with
probability at least one half it spans at most $\mu/4$
edges by expectation. Remove an endpoint per edge and trim
to $\lfloor\delta n/(32C)\rfloor$ points.

Use $Y=\varnothing$. For **every** intrinsic maximum $T$
off this pool, (1) and Ramsey growth give $d=O(\sqrt C)$.
Assign every pivot having a joint move, arbitrarily among its
options. On the position graph let $J$ denote just the original
adjacencies between exterior tips, with free positions isolated.
For every nonnegative integer $D$,
$$
 \sum_{i:\deg_J(i)\le D} w_i\ \le\ (D+2L+1)d.                  \tag{6}
$$

To see this, a new projected edge outside $J$ must use a
pivot from one position and a tip from the other. Pivots
are independent, and two adjacent tips already give an edge
of $J$. Orient each new edge from its witnessing tip toward
the position of that pivot. Outdegree is at most $L$ because
pivot groups are disjoint. On the positions of $J$-degree
at most $D$, every induced subgraph now has average degree
at most $D+2L$. Greedy colouring in reverse removal order
gives $D+2L+1$ independent classes. Each class alone earns
its entire weight, at most $d$.

Thus at most $2(D+2L+1)d$ pivots can be free or assigned
to positions of degree at most $D$, since each position
represents at most twice its weight in pivots. In particular
if the exterior tips are independent, all but
$O(\sqrt C\log C)=o(p)$ pivots lack these exchanges.
More generally, taking $D=\lfloor\sqrt C/\log^2 C\rfloor$
leaves only $o(p)$ exceptions. Apart from these exceptions
each pivot either has **no** joint move or is assigned to a
tip with more than $D$ neighbours among the other assigned
tips. If the region consists of vertices with no bare
neighbours, the first case forces the extra disjoint blockers
from Section 2 on every choice of spine and surviving tip.
The complete mixed graph control in Section 4 therefore
cannot explain failure on this sampled pool by itself.

### Counting only conflicts that can prevent a joint return

There is a stronger local price with no independence theorem
as input. For each tip position $i$ count

* $e_i$ other tip positions whose two tips form an original
  bare pair or a triangle with a point of $T$ not paid by
  either of those positions,
* $h_i$ triangles of exterior tips incident to its tip.

Set both counts to zero for free positions. Then
$$
             \sum_i\frac{w_i}{1+L+e_i+\sqrt{h_i}}\le 8d.          \tag{7}
$$

Indeed select positions independently with probabilities
$r_i=1/[4(1+L+e_i+\sqrt{h_i})]$. Draw a directed edge from
each tip position to every other position containing a
pivot adjacent to that tip. Outdegree is at most $L$. On
each selected arc discard its source. This handles every
remaining violation involving a pivot, including a triangle
with two external tips and a pivot. For each selected pair
or triple counted above discard the member with highest
sampling probability, breaking ties in advance. Make all
discard decisions on the initial sample.

Conditional on selecting $i$, the chance of discarding it
is at most
$$
       L/[4(1+L)] + e_i r_i + h_i r_i^2
          \le 1/4+1/4=1/2 ,
$$
where $h_i r_i^2\le\sqrt{h_i}r_i$. The remaining positions
work simultaneously by the original clique test. Their
expected weight is at least the left side of (7) divided
by eight, proving the bound.

Consequently outside $o(p)$ pivots, every assigned position
has either at least $\sqrt C/\log^2 C$ actual pair conflicts
or at least $C/\log^4 C$ triangles on the assigned tips.
This follows by applying (7) to positions below both
thresholds and using $w_i\ge |B_i\cap P|/2$. Large degree
arising solely from edges marked by unrelated vertices does
not pay this bill. Both (6) and (7) apply to every assignment,
with the exceptional pivots allowed to vary.

[Checks](diamond_returns.py) exercise the cap formula, the
actual support changes and charged-triangle bound.
