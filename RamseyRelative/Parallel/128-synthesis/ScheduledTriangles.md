# Scheduling omissions gives a full fractional triangle packing

The two responses of [TrianglePayments](TrianglePayments.md) can
be iterated with the fractional cover itself as the request.
This removes the rounding loss in the packing step. One packing
works for **every** starting selection. Two further actual
selections realize all three opposite-pair choices simultaneously
on nearly its entire mass in the concentrated case. This gives a
source of the flips in [AdaptivePairings](AdaptivePairings.md)
without assuming high expected collision cost.

## 1. The packing theorem

Let $G$ be four-clique-free of maximum order $n=L(C)$ at safe
cap $C$. Safe sets avoid triangles and edges in no triangle.
Fix $1\le k\le C$, $r=C-k+1$, and $H=G-Z$ for $|Z|\le k-1$.
All safety tests in a graph use that graph's own witnesses.
Give the vertices of $H$ probability weights $w$ with support
$U$ such that every intrinsic safe $r$-set of $H$ weighs at
least $t>1/2$. Put $h=2t-1$ and $\delta=2-3t$.

For $V\subseteq U$ write $\nu_w(V)$ for the maximum total
mass on triangles in $V$ with load at each point at most its
weight. Then
$$
                         \boxed{\nu_w(U)\ge h.}                   \tag{1}
$$
More generally, take any $D\subseteq V(H)$ with
$|Z|+|D|\le k-1$. In $H'=H-D$ take any independent set $I$.
Put $N=N_{H'}(I)$ and $V=U-(D\cup I\cup N)$. Then
$$
              \nu_w(V)\ge h+w(D)+w(I)-w(N).                       \tag{2}
$$
Triangles on $V$ are unchanged by this deletion. Since
$3\nu_w(V)\le1-w(D)-w(I)-w(N)$, we obtain
$$
               w(N)\ge 2w(I)+2w(D)-\delta .
$$
Thus after any allowed preliminary deletion every independent
set must expand in the original weights up to the same additive
loss. Taking $I$ empty gives $w(D)\le\delta/2$, and taking both
sets empty gives $t\le2/3$.
The weights need not be optimal and no mark tie-break is used.

**Proof.** For any safe row $A\subseteq V$ of $H'$, attach
$k$ independent sites with identical neighbourhood $A\cup I$
to $H'$. This row is safe. No old bare edge gains a tip, and
a new four-clique would require a triangle in the row. Order
exceeds $n$, so some safe excess uses a site. Its old part
contains an intrinsic safe $r$-set $F$ of $H'$ missing $I$ and
meeting $A$ independently. Indeed the contacts to $I$ are bare
and any row edge would complete a triangle with the site.
Restart at $H'$ with row $I\cup(F\cap A)$, which is independent.
The second response $S$ misses that row. Both responses miss $I$
and each point of $A$ is omitted at least once between them.
They are safe also in $H$, so both weigh at least $t$.

Let $x$ be a fractional vertex cover of the triangles on $V$,
truncated to $[0,1]$. Request omission rates $q_v=(1-x_v)/2$
on $V$. Their sum on each triangle is at most one, and on each
bare edge at most one even when newly bare in $H'$.

Use the prefix rule of [OmissionSchedule](OmissionSchedule.md).
After $j$ rounds let $A$ consist of points in $V$ with fewer
than $2jq_v$ omissions in the $2j$ responses. It is safe in
$H'$: a whole forbidden clique would have fewer than $2j$
omissions, although every response missed it at least once.
Start at $j=0$ and use the two responses above on this $A$.
Every lagging point receives at least one new omission and each
target increases by at most one. Induction gives at least
$2jq_v-1$ omissions for every point at every prefix.

Average the weights of the responses and let $j$ grow. This gives
$$
 t\le w(N)+\tfrac12\big(w(V)+\sum_{v\in V} w_v x_v\big).
$$
All mass on $D\cup I$ is omitted. Minimizing over $x$ and
applying finite linear programming duality proves (2). In
particular we never have to round a fractional triangle cover
to a vertex deletion. More precisely, a violation with gap
$\epsilon$ between the proposed lower bound in (2) and the
fractional optimum requires no limiting operation. After
$j>w(V)/\epsilon$ rounds the average weight estimate, with
error at most $w(V)/(2j)$, contradicts the assumed minimum.
Hence some site installation must succeed by then.

## 2. Three choices on one packing

Fix a packing of mass $\nu\ge h$ from (1). Take **any** intrinsic
safe $r$-set $Q$ of $H$, including one obtained after further
deletions. Use the two responses above with $D=I=\varnothing$
and row $Q$ (the row argument works on all of $H$).
Write $c_v=2-1_Q(v)-1_F(v)-1_S(v)$. No point occurs three times,
so $c_v\ge0$ and $\sum w_v c_v\le\delta$.

Every packed triangle on which a corner occurs fewer than twice
costs at least its mass in this last bill. Consequently on mass
at least
$$
                           \nu-\delta\ \ge\ 5t-3                  \tag{3}
$$
all corners occur twice. Each of $Q,F,S$ takes exactly two
corners there and they omit three different corners. In particular
the two flips are witnessed by the **same** $F,S$ across this
entire family. The three classes $Q\cap F,Q\cap S,F\cap S$
are disjoint, and $Q\cap F$ is independent. Every triangle in
their union is rainbow, since taking only two classes would put
it in one safe selection. The active packing projects onto each
pair of classes as a fractional matching with vertex capacities
$w$. This conclusion allows overlaps and does not assert an
integral triangle factor.

There is a useful integral form. If every $a$ points have weight
at most $\epsilon$ (also for smaller sets), any maximal disjoint
family of active triangles of size $l$ satisfies
$$
                     \lceil 3l/a\rceil\epsilon\ge \nu-\delta.
$$
Its vertices cover the active packing. One may take
$a=k-1-|Z|$ when positive and $\epsilon=\delta/2$ by (2).
For $a=1$ in the exact-maximum minimum-marked setting one can
instead use $\epsilon=\delta$ by
[OmissionSchedule §3](OmissionSchedule.md).
The constant in (1) is tight for the response argument alone.
On disjoint triangles with uniform weights and $r$ twice the
number of triangles, each maximum takes two corners per component,
$t=2/3$ and $\nu=1/3$. For any safe row one can omit its sole
point in a component or either point if it has two, and the
second response can omit the remaining intersection. All mass
then realizes the three choices. This control is below maximum
order for large $r$.

These estimates concern the actual responding sets. A prescribed
pair of shores need not agree with the three classes.

## 3. One funded deletion

Now let $t$ be the minimum possible largest marginal of a law
on intrinsic safe $r$-sets of $H$, still assuming $t>1/2$.
Take the dual probability weights $w$ by finite minimax. In an
optimal law each support vertex has marginal $t$ by equality
of expected payoffs, so $N_0=|U|\le r/t$.

Assume every further deletion of at most $b$ points leaves
intrinsic safe rank at least $r$. At the least failing cap one
may take $b=n-M(C-k)-1-|Z|$, where $M(j)$ denotes triangle-free
Ramsey order, $M(0)=0$. Indeed any remaining graph above that
smaller order has rank at least $r$. Necessarily $b<N_0$, since
a survivor cannot miss all the support.

For every integer $L\ge1$ with $6L+1<b$, and any $D\subseteq U$
of size $a\le k-1-|Z|$ with $a+6L+1<b$, put $u=w(D)$. Then
$$
 \boxed{\displaystyle
 \delta\ \ge\ 2u+
 \frac{2(b-a-6L-1)(h+u)}{(2+2/L)(N_0-a)}.}                        \tag{4}
$$
One may take the $a$ heaviest points, so $u\ge a/N_0$.
Even at $a=0$, for $b\to\infty$, $b=o(r)$ this improves the
coefficient $4/27$ of [ReversiblePairs §5](ReversiblePairs.md) to
$$
                   \delta\ge(2/9-o(1))\,b/r.                      \tag{5}
$$
Indeed take $L=\lfloor\sqrt b\rfloor$. It suffices to consider
$\delta=O(b/r)$, so $th\to2/9$.

**Proof of (4).** Use (2) with $I$ empty to pack mass at least
$h+u$ off $D$. By moving along linear dependencies of positive
incidence columns until one disappears, retain all loads with
independent columns. Column sums three preserve total mass.
Use the grouping lemma of [ReversiblePairs §5](ReversiblePairs.md)
on those columns. It partitions them into groups of at most
$6L+1$ vertices each, with the sum of their vertex counts at
most $(2+2/L)(N_0-a)$. Briefly, in each large component group
connected batches of at least $L$ and at most $3L$ triangles
up a rooted incidence tree, passing fewer than $L$ residual
triangles per node. Each batch of $j$ costs at most $2j+1$.
Including the last residue gives at most $2e/L$ batches in a
component of $e\ge L$ triangles. Small components are taken whole.
Independence gives at most one column per vertex on average in
each component.

Order groups by decreasing mass per vertex billed and take a
maximal prefix within budget $b-a$. Its mass is at least
$(b-a-6L-1)(h+u)/((2+2/L)(N_0-a))$ by the average density
(and $b<N_0$ if all groups fit). Delete their union together
with $D$. A surviving $Q$ is safe in $H-D$. Obtain $F,S$ by
the two row operations in $H-D$ on $Q$ and $Q\cap F$. All
three omit $D$, charging $2u$. Each selected triangle is absent
from $Q$, and $F,S$ take at most four corners in total, charging
twice its mass by the same $c_v$ argument. This proves (4).

A violation either gives an order-increasing row operation or
an explicit deletion leaving cap at most $C-k$. At the stated
first-failure budget this contradicts smaller-cap comparison.
If total deletion is below $M(k)$, disjointly adjoining a
triangle-free extremizer of cap $k$ increases order directly.
The result does not force the marginal regime $t>1/2$ or show
that the available deletion price always violates (4).

[Checks](scheduled_triangles.py) test the schedule, dual
prices, joint choices and grouped deletion arithmetic.
