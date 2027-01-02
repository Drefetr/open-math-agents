# Returning both shores after removing a rectangle

We can open both shores without a connectivity assumption. A
single new vertex pays for removing an entire rectangle of bare
contacts. Failure requires one common exterior selection admitting
too many returns **across** the two shores. The obstruction can
first appear arbitrarily far below maximum rank, even when every
individual shore point has its own private maximum. We give a
family and identify where it fails the order requirement.

## 1. A funded test

Use the actual remainder $R$ of [PentagonVetoes](PentagonVetoes.md)
or any four-clique-free graph of intrinsic safe rank $c$ with
independent shores $X,Y$ completely joined by bare edges. Every
maximum must meet a shore. In the application this follows even
for ambient maxima, and comparison at $c$ and order $M(c)$ give
intrinsic rank $c$. Here all witnesses are intrinsic to $R$.
A safe set excludes triangles and edges with no common neighbour.

Write $W=V(R)-(X\cup Y)$. For a safe $T\subseteq W$ put
$$
 r_T=c-|T|,\qquad
 A_T=\{x\in X:T+x\text{ is safe}\},\quad
 B_T=\{y\in Y:T+y\text{ is safe}\}.
$$
Then $r_T\ge1$ and $|A_T|,|B_T|\le r_T$ by independence within
each shore. Call $A_T$ a positive trace when $|A_T|=r_T$, and
likewise for $B_T$. These are precisely the shore traces of
maxima. Call an $(r_T+1)$-subset of $A_T\cup B_T$ a negative
trace. It necessarily uses both shores.

Choose $H\subseteq X\cup Y$. Remove exactly the rectangle
$(H\cap X)\times(H\cap Y)$ and add one vertex seeing exactly
$H$. The output has cap at most $c$ **if and only if**
$$
 H\text{ meets every positive trace},\qquad
 |H\cap(A_T\cup B_T)|\le r_T\quad\text{for every }T.              \tag{1}
$$
The second condition says $H$ contains no negative trace.

Indeed no removed edge belonged to any triangle and the new
neighbourhood is independent. Thus all surviving old edges retain
exactly their old tips and all new contacts are bare. An excess
using the new vertex is exactly an old maximum missing $H$ plus
that vertex. Without it, any new excess must use both shores,
hence only shore points of $H$. Every available point there can
now return at once, since no edge remains among them. This proves
both directions, including preservation of four-clique exclusion.

At order $M(c)$ in the comparison range, (1) must fail. In
particular for **every** pair of transversals of the two positive
families there is a single $T$ with more than $r_T$ available
points in their union. For example if the two minimum transversal
numbers sum to $t$, a negative trace must already appear at
$r_T\le t-1$ inside every such minimum union. This cutoff depends
on the actual traces. A uniform constant cannot replace it on
the local hypotheses below.

## 2. Paired exchanges in a minimal obstruction

Keep any inclusion-minimal insoluble family of the signed traces.
For every negative trace $E$ of that family, there is one $H$
satisfying all remaining constraints and containing $E$. For
each $v\in E$, removing $v$ cures that violation and creates
no negative violation. Hence there is a positive trace $P_v$
with $P_v\cap H=\{v\}$. Thus every simultaneous excess in this
core requires $|E|$ distinct private maxima, each seeing exactly
one of its returning points. Conversely for a positive trace
$P$, take a solution missing only that constraint. Adding any
$v\in P$ forces a negative trace meeting $P$ just at $v$.

This also yields a test involving only ranks and counts of
actual traces. With $a,b$ the minimum positive sizes on the two
shores, every such $E$ has
$$
 |E\cap X|\le |X|-a+1,\qquad |E\cap Y|\le |Y|-b+1.
$$
Use the private trace at one point of each side. More generally
let $\mathcal P,\mathcal E$ be the distinct inclusion-minimal
positive and negative traces respectively. At tight order for all
$0\le p,q\le1$,
$$
 \sum_{P\in\mathcal P}(1-p)^{|P\cap X|}(1-q)^{|P\cap Y|}
 +\sum_{E\in\mathcal E}p^{|E\cap X|}q^{|E\cap Y|}\ge1,
$$
with zeroth powers one. Otherwise independent sampling on the
two shores gives (1) by the union bound. The private trace
argument needs no independence between sampled events.

## 3. Failure first at the full width

For any $p\ge2$ take two shores of size $p$ with their complete
join. Add $m=2p-1$ disjoint switch edges with ends labelled
zero and one. Allocate $p-1$ switches privately to each shore
and one common switch. Within each shore assign the $p$ words
consisting of the zero word and the unit vectors of length $p-1$.
A shore point sees the end **opposite** its word on each private
switch of its shore, and no end on the other private switches.
On the common switch assign zero to all of $X$ and one to all of
$Y$, again joining to the opposite end.

Finally take a path $u-w-v$. Join $u$ to every zero end and $v$
to every one end. There are no further edges. This is triangle-free.
No switch end sees both shores, no shore point sees both ends of
a switch, and each end of the path sees an independent set.

Temporarily erase the whole shore join. For a prescribed nonempty
set $S$ of $k$ shore points let $l$ count switches on which both
values are required. The largest possible exterior size is
$$
                         \max(1+m-l,2).
$$
Taking $w$ allows one end on every consistent switch, and taking
both $u,v$ excludes all switches. A single path point cannot do
better than $w$. For $k'$ words on one nonempty shore, at least
$k'-1$ private coordinates disagree. If both shores occur there
is also the common disagreement. Hence $l\ge k-1$.

Set $c=m+2=2p+1$. Every proper $S$ now gives total size at most
$c$, since $k+2\le c$ and $k+1+m-l\le c$. With no shore point
the rank is $m+1$. Each singleton attains $c$, so the original
rank is exactly $c$ and the unique positive transversal is the
whole shore union. But that union and $\{u,v\}$ give $c+1$
after erasure. This is the only possible excess, since the branch
using at most one path point always fits. The sole negative trace
has deficit $2p-1$, attaining the transversal cutoff. Also every
two different points within either shore have a three-edge path
through a private switch and cannot share a row pinning all their
bare neighbours.

## 4. A repair at every width

After choosing any positive transversal $H$, one can add a star
from a fixed $x\in H$ to an independent set $J\subseteq W$
at distance at least three from $x$ in the output of Section 1.
Every new contact is bare and no tips change. It suffices that
for every $T$ violating (1),
$$
   x\in H\cap(A_T\cup B_T),\qquad T\cap J\ne\varnothing,\qquad
   |H\cap(A_T\cup B_T)|=r_T+1.
$$
Indeed every old excess then has to contain $x$ and a point of
$J$. More generally take any family of new edges between $H$
and $W$ that create no triangle together. For each $T$ the new
contacts between $H\cap(A_T\cup B_T)$ and $T$ must have matching
number at least $|H\cap(A_T\cup B_T)|-r_T$. This suffices and
is necessary for this augmented output. On the union of the two
sets all old selections are safe. By König the number of points
one must omit is the matching number. All other possible excesses
were already excluded by the positive transversal and the form
of the removed rectangle. The installation is common to every
test even though the matching may vary.

In the family take the zero word $x$ of $X$. After removing the
whole join its neighbours are the new vertex and switch ends
labelled one, since its common bit is also zero. The neighbours
of $u$ are $w$ and ends labelled zero. Thus $xu$ is a legal
bare addition. It kills the unique excess at **every** width.
The cap is still attained by taking the new vertex, $w$ and one
end per switch. This separates failure of every plain rectangle
from failure with even one further contact.

The order is $6p+1$. The inherited four-point step from
[CrossingErasures §6](CrossingErasures.md) gives
$M(2p+1)\ge M(3)+4(2p-2)=8p$.
So the family fails the order screen. It tests a general complete
bare join, without claiming a realization of all five terminal
conditions. The issue left open is excluding these coupled
excesses at Ramsey order or finding a different funded opening.
[Checks](shore_rectangle.py) recompute intrinsic ranks and test
the full-width obstruction.
