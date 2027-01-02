# Paying a separator from all the parts it releases

The [rank and support price](SupportPrice.md) admits a third
credit. It pays for splitting the surviving graph into regions
whose intrinsic safe sets can be taken **in arbitrary combination
in the original graph**. The credit comes from the inverse
Ramsey scale of the orders of the regions. It is available even
if neither the global rank nor the support count changes.

In particular, after deleting at most an arbitrarily small
fixed fraction of the original graph we obtain one such partition
with the following properties at a least failure of large cap $C$.
Write $n$ for the original order.

* Parts of order $\Omega(n)$ together contain all but an arbitrarily
  small fraction of the original vertices.
* In each such part, a set of $a$ points separated from at least
  $a$ others costs
  $\Omega((n/C)\sqrt{a\log(e^2+a)})$ internal deletions.
  The graph for this assertion uses original bare edges, opposite
  tips of diamonds and certain edges with a tip in another part.
  Bare edges created solely by the preliminary deletion are **not**
  needed.
* The cost holds jointly for simultaneous refinements, with
  a price for deleting shared external witnesses just once.
  It implies short paths after physical deletions, even when
  those deletions also remove all uses of a point as a spine
  endpoint.

No four-clique-free independence preprint is required. The
large parts need not be counterexamples at their own caps.

## 1. The product condition

Use one four-clique-free $G$ of safe rank $C$ and order
$n>M(C)$ at the least failing cap. Safety excludes triangles
and bare edges (edges without a common neighbour). A state
consists of deleted vertices $Z$ and a partition $\mathcal P$
of the rest into nonempty parts. Call it admissible if the
union of **any** intrinsic safe selections in $G[P]$, one
per part $P$, is safe in $G$.

Here is the exact list of forbidden configurations, all on
surviving points.

1. An originally bare edge between parts.
2. A triangle on three different parts.
3. A triangle $xyz$ with $x,y$ in one part, $z$ in another,
   and a tip $w$ of $xy$ in the part of $x,y$.

Each is necessary by using singletons or the intrinsically
allowed pair $xy$ together with $z$. The fourth point $w$
need not be selected. Conversely an original violation in a
union must cross parts, and a selected pair on an internal
edge requires a tip in its own part. This proves sufficiency.
Deleting further vertices within parts preserves admissibility.
For a proposed partition, deleting a set gives admissibility
exactly when it hits all listed configurations, including the
fourth point in type 3. This uses original bareness throughout.

The three-part rule matters. In a single triangle the partition
into singletons passes every two-part restriction and fails on
the full union. Every binary split is admissible because the
internal pair is bare in its part. Thus iterating the
[binary tip test](TipConnectivity.md) with only the original
bare edges and no record of other surviving regions is invalid.

## 2. A finite credit with a global budget

Write $s(J)$ for intrinsic rank and $e_2(J)$ for the number of
edges with at least two tips in $J$. For an admissible state put
$$
 H=G-Z,\quad i=C-s(H),\quad
 F(\mathcal P)=\sum_{P\in\mathcal P} f(|P|),\qquad
 f(x)=\sqrt{x\log(e^2+x)} .
$$
Here $e$ inside the logarithm is Euler's number. **Only** the
whole remainder supplies the rank term. In general its intrinsic
rank need not dominate the sum of the part ranks.

Put $M(0)=0$, $m_j=M(j)$ for $1\le j<C$, $m_C=n$ and
$K=\max_{1\le j\le C} f(m_j)/j$. Then
$$
 \sum_{P\in\mathcal P}s(G[P])\le C,\qquad F(\mathcal P)\le KC.       \tag{1}
$$
Indeed take actual intrinsic maxima in the parts together and
apply smaller-cap comparison separately to their orders.
In particular $K=O(1)$ by [classical Ramsey growth](RankLoss.md),
since $M(C)<n\le M(C-1)+C+1$ by a closed-neighbourhood return.
The same growth gives $n=\Theta(C^2/\log C)$.

Fix $1\le r\le C$ and positive prices $\lambda,\mu,\tau$
satisfying
$$
 \lambda j+\mu e_2(G)+\tau(KC-f(n))\le B_j=n-M(C-j)
               \qquad (r\le j\le C).                              \tag{2}
$$
Maximize over admissible states
$$
 \Phi=\lambda i+\mu(e_2(G)-e_2(H))
      +\tau(F(\mathcal P)-f(n))-|Z|,                              \tag{3}
$$
preferring fewer deletions in a tie. The original one-part state
scores zero. Thus $i<r$, since a loss of $j\ge r$ costs at
least $B_j$. Also $|Z|\le\lambda r+\mu e_2(G)+\tau(KC-f(n))$.

For every additional deletion $W$ and any resulting admissible
partition $\mathcal R$, even if obtained by regrouping, we have
$$
 \boxed{ |W|\ \ge\
 \lambda [s(H)-s(H-W)]+\mu [e_2(H)-e_2(H-W)]
         +\tau [F(\mathcal R)-F(\mathcal P)]. }                   \tag{4}
$$
This follows by comparison. A lower bound on the rank drop
can be given by returning points to all sufficiently large
intrinsic selections in $H-W$, testing their returns in $H$.

There is a forward version. Start at one part and take any
strict improvement certified by violating (4) in the current
state. The gains telescope even if successive partitions are
unrelated. At the first loss $j\ge r$, (2) and positive score
give $|Z|<B_j$, an actual smaller-cap reduction. Otherwise
strict improvement terminates after finitely many states.
A single local improvement need not itself pay the original
Ramsey difference.

**Scale.** For any fixed $0<\epsilon<1/4$, take
$r=\lfloor\epsilon C\rfloor$. One can take
$\lambda,\tau=\Theta_\epsilon(n/C)$ and
$\mu=\Theta_\epsilon(1/C)$ with $|Z|\le\epsilon n$.
Indeed $e_2(G)\le nC/2$ by neighbourhood safety and
$B_j\ge M(r)+1=\Omega_\epsilon(n)$ for $j\ge r$.
Choose all three constants sufficiently small. Moreover
the total order in parts of size at most $\delta n$ is at most
$$
       KC\,\delta n/f(\delta n)=O(\sqrt\delta\, n)
$$
for each fixed $\delta>0$ and sufficiently large $C$, by (1)
and the decreasing ratio $f(x)/x$. Choose $\delta$ small to
make this at most $\epsilon n$. Thus at most $1/\delta$
large parts cover at least $(1-2\epsilon)n$ vertices.

### A profitable split when no rank or support has been lost

Take a triangle-free Ramsey extremizer at cap $b$. At any old
vertices attach $h$ paths of length two with distinct fresh
internal points and leaves, where $h$ grows and
$h=o(b/\log b)$. The rank is exactly $C=b+h$ by taking the
leaves and an old maximum, with at most one point per new
internal-leaf pair. Delete all $h$ internal points and take
the old core and the individual leaves as separate parts.
The rank does not change and there were no twice-supported edges.
The new credit in (4) is
$$
 \tau [h f(1)+f(M(b))-f(M(b)+2h)]
                =\tau h(f(1)-o(1)).
$$
This beats the actual cost $h$ even for $\tau=1$. The derivative
bound in §3 gives the estimate. These controls have
$n/M(C)\to1$ since $M(C)-M(b)\le h(C+1)$ by closed-neighbourhood
deletions. They are below first-failure order by disjoint union
with pentagons and edges. This separates the two local prices,
without claiming that the controls satisfy (2).

## 3. Joint separators and their physical witnesses

Use the state in (4). Keep some part cores intact while
splitting parts and paying for witnesses anywhere. For a part
$P$ of order $m$ write $w_P=1+\tau f(m)/m$.
Let $z_P=|W\cap P|$. Refine each $P-W$ into nonempty pieces,
keeping a largest one as the main piece. Sum $f(a)$ over
the orders of all **other** pieces in all parts, calling the
sum $S$. An empty remainder contributes zero. Then
$$
 \boxed{\sum_P w_P z_P\ \ge\
   \lambda [s(H)-s(H-W)]+\mu[e_2(H)-e_2(H-W)]+\tau S/4 .}         \tag{5}
$$
Indeed $f(m-z)\ge (1-z/m)f(m)$. For $0<a\le b$ the derivative
satisfies $f'(x)\le 3f(x)/(4x)$ for $x>0$, since
$\log(e^2+x)\ge2$. Thus $f(a+b)-f(b)\le3f(a)/4$ by the
decreasing ratio. Add the other pieces to the largest one
successively and use (4). The total vertex weight is at most
$n+\tau KC=O_\epsilon(n)$. Weights in a large part are bounded
by a constant depending on $\epsilon,\delta$.

Here is a direct transversal test. Prescribe any refinement of
the undeleted parts, and protect one point or a whole set of
points in each desired piece. Make the list of new violations
from §1. If a set $W$ outside the protected points hits that
list, the retained pieces qualify in (5). For example if
each part is split in two with at least $a_P$ protected in
each half then $S\ge\sum_P f(a_P)$ over split parts.
The transversal may use tips in unsplit parts. The **same**
vertex pays only once even when needed for many different
cuts. A violation of this bound is a strict gain in (3).

In particular split just $P$ along $A,B$ after deleting $W$
within $P$, leaving all other parts fixed. The complete
obstruction list consists of

* an original bare edge across $A,B$,
* an edge across $A,B$ with a tip in another surviving part,
* an edge inside $A$ or $B$ with tips on both sides.

The second case is exactly the new three-part violation.
A previously admissible two-part triangle cannot acquire a
new internal tip by refinement. Hence these tests suffice.

For example a prescribed set $A\subset P$ with $0<|A|\le m/3$
forces many disjoint witnesses on $P-A$. In the initial split
$A,P-A$ project each obstruction onto **all** its vertices in
$P-A$, a set of size one to three. A maximal disjoint packing
of projections has union $W$ meeting all obstructions. If
$|W|>m-2|A|$ it already has size greater than or equal to
$m/3$. Otherwise (5) gives $w_P |W|\ge\tau f(|A|)/4$. Thus
there are at least
$$
        \tfrac13\min\{m/3,\ \tau f(|A|)/(4w_P)\}                   \tag{6}
$$
disjoint projections. In a large part this is
$\Omega_\epsilon((n/C) f(|A|))$ with $\delta$ fixed as above.
Disjointness here is only on $P-A$. Tips in other parts may
be shared, for which the simultaneous weighted test is needed.

## 4. Short paths under loss of support

On the vertices of one large part $P$ form a graph using
the following steps.

* Use an original bare edge or an edge with a tip in another
  surviving part.
* Between any two tips in $P$ of an edge inside $P$, use a
  step witnessed by both endpoints of that edge.

Let $D$ be any set of surviving vertices, possibly in several
parts. Set $w(D)=\sum_R w_R |D\cap R|$. Recompute the steps
on $P-D$, using only surviving tips and spine endpoints and
always testing bareness in $G$. Call the result $J_D$. A split
into unions of its components passes the tests of §3 for the
surviving partition. Hence for $W\supseteq D$ every separation
of $J_W$ with smaller shore of size $a>0$ satisfies
$$
                w(W)\ge \tau f(a)/4.                              \tag{7}
$$
This bound also applies when deleting the ordinary outside
neighbours of a set in $J_D$, since further deletion only
removes steps. In particular for $D\subseteq P$ we can pay
in physical vertices at rate $L=\tau/(4w_P)$.

For $1\le a\le m/2$ and $w(D)\le\tau f(a)/8$, any two surviving
sets of at least $a$ vertices are within $O_\epsilon(\log\log n)$
steps. To prove this grow a ball from either set in $J_D$.
At size $x\ge a$ write $y$ for the next size. If
$y\le(m-|D\cap P|)/2$, delete its new layer as well. The remaining
shore outside the enlarged ball has at least $x$ points,
so (7) gives $y-x\ge Lf(x)/2$. This exceeds a fixed positive
multiple of $x$ since $L=\Theta_\epsilon(n/C)$ and $m\le n$.
From $x\ge1$ one step already reaches $\sqrt n$ for large
$n$ unless the half threshold is exceeded. Thereafter
$y\ge c_\epsilon\sqrt{nx}$, using $\log(e^2+x)\ge(\log n)/2$.
Thus $\log(n/y)\le\tfrac12\log(n/x)+O_\epsilon(1)$.
After $O(\log\log n)$ steps the ball has positive density
or has passed half. Multiplicative growth crosses half in
bounded further time, and the two balls intersect.

All physical spine endpoints are required to survive $D$.
The path need not have distinct spine endpoints at its own
different steps. If $D$ leaves fewer than two disjoint sets
of size $a$, the distance conclusion also holds by intersection.

For example one can route a sequence of pairs of distinct
vertices in $P$ with no repeated resources **inside** $P$,
provided each pair avoids the resources already used. Delete
each path and all its internal spine witnesses before proceeding.
With $a=1$ this works for $\Omega_\epsilon(n/(C\log\log n))$
pairs since each path costs $O_\epsilon(\log\log n)$ points.
External tips can repeat in this statement. To forbid their
reuse too, delete them as well and apply the same stopping
test on $w(D)$. A single tip from a very small part can be
expensive, so the unweighted count is not asserted in that case.

The price and the short paths apply in one partition of the
original graph. They do not imply that the whole graph has
this diameter using just bare edges and diamonds. In particular
the external tips in the second obstruction of §3 are genuine
and can disappear when a different region is removed. The
unresolved issue is to force enough paid refinements or rank
returns to reach the original order contradiction.

[Checks](partition_price.py) compare the product condition with
actual selections, test the three-part obstruction and verify
the joint inequality on a local control. No numerical Ramsey
endpoint is used.
