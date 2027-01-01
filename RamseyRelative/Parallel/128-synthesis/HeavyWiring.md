# Putting a Ramsey graph on existing heavy neighbours

[LightLinks](LightLinks.md) forces a large simultaneous selection
among the expensive neighbours of a group of owners. We can
change the graph on those very neighbours before testing the
selection. A Ramsey graph is used **on old vertices**, with
no new vertices for its labels. Each common tip that would
spoil the installation can be deleted once, regardless of how
many conflicts it creates. Some tips can be protected for free
by choosing the placement.

This gives an order gain when short paths between the heavy
vertices are sufficiently dispersed, even with some arbitrarily
congested tips. We also give a conditional probability bound
that lets the two treatments coexist.

## 1. The order construction

Use the notation of [ExteriorRows](ExteriorRows.md). Thus $H$
is four-clique-free of safe rank at most $c$. Original safety
excludes bare edges and triangles. The safe set $D$ has the
property that a clear selection (originally safe, containing
no isolate or edge of $H[D]$) has at most $c-p$ points.
Let $X$ consist of $t$ independent vertices outside $D$.
Let $B$ be any subset outside $X\cup D$.

Prepare $r\le p$ packets, each assigned to one owner $x\in X$.
Each packet $E$ is a singleton $\{x\}$ or a subset of $N_H(x)$.
Use the row
$$
        R_E=E\cup(D-N_H[E]),\qquad |D\cap N_H[E]|\le p-r.
$$
Require $E\cap B=\varnothing$. For every owner require the
following property on every clear $T$. If $x\in T$, or a bare
neighbour of $x$ is in $T-B$, or a pair in $T-B$ completes
a triangle at $x$, then some assigned row is blocked by $T$.
Blocked means $T$ contains an isolate or edge of the row.
One can simply cover the singleton and link tests outside $B$
as in ExteriorRows. An independent packet excluding one end of
a pair also suffices. Thus $B$ can contain all remaining heavy
neighbours, no matter how many.

Take any deletion $Y\subseteq V(H)$ and add edges on $B-Y$
to $H-Y$, creating **no new triangle**. Require a triangle-free
graph of independence at most $q$ on $B-Y$ whose edges are
all bare in this output. We use $0\le q\le t$.

**Order theorem.** With $L(c)$ the maximum four-clique-free
order at cap $c$,
$$
              L(c)\ge |H|+p+t-q-|Y|.                              \tag{1}
$$
In particular if $|H|=L(c)-p$, every such wiring costs
$q+|Y|\ge t$. The choice can depend on $H$ and all the rows,
but is fixed before considering any selection.

**Proof.** Add $p+t-q$ mutually nonadjacent sites, one per
packet and the rest with full row $D$, restricting each old
row to surviving vertices. No row meets $B$, so the wiring
remains bare. Each row was safe in $H$ and no new edge lies
inside it. Hence no four-clique is created and no original
bare edge gains a tip. The old part $T$ of any safe output
selection is originally safe, with $|T\cap B|\le q$.

With no selected site the old cap holds. If only packet sites
are used, choose any used packet. Dropping $D\cap N_H[E]$
makes the old part clear, by isolation of the retained
isolates and the triangle test on retained edges. This pays
for all $r$ packet sites.

With a full site used, $T$ is clear. If $m$ sites are unused
then at most $m$ owners have a blocked packet, since blocking
by surviving points persists after deletion. From $T$ drop
$T\cap B$ and insert every owner without a blocked packet,
including deleted owners if applicable. These owners were
absent, have no surviving blocker and can be inserted together
by independence. This is a comparison in $H$ and the result
is clear. Thus $|T|-q+t-m\le c-p$, exactly the required cap.

The proof allows $Y$ to meet even $D$ or $X$. Deleted labels
are available only in the original comparison. In particular
there is no assumption that a witness in $H$ survives in the
output with its original tips.

### Application to one least failure

Write $M(a)$ for maximum triangle-free order at independence
at most $a$. At a least failure take $n=L(C)>M(C)$. Applied
to a remainder of cap $c<C$, (1) contradicts comparison if
$$
              n-|H|+|Y|<n-M(c)+p+t-q .
$$
At $c=C$ use the actual order slack $n-|H|$. In particular,
in the [two-pivot opening](ExteriorRows.md) with original
deletion $Y_0$ and $p=h+1$, use
$H=G-Y_0+oj$ for testing paths and adding edges. Take owners
and $B$ outside the pivots and $D$. As there, use original
safety plus exclusion of $oj$ for the old comparison and
original tests on surviving points. All packet and full rows
avoid the pivots. The new wiring has no triangle in $H-Y$,
and if both pivots survive their contact stays bare. The
comparison with restored owners preserves exclusion of $oj$.
The original clear bound therefore gives
$$
                        |Y_0|+|Y|+q\ge h+1+t.                     \tag{2}
$$
This version permits $Y$ to contain pivots. In all cases
the first deletion and the further deletion are disjoint.

### Shared rows and a regional Ramsey bound

For a direct application to LightLinks, use independent $D$.
Take any exterior owner set $X$, now possibly with edges,
and $B$ disjoint from $D\cup X$. Suppose every clear $T$
compatible with all packet rows misses $X$ and can insert
any safe subset of $X$ after dropping $T\cap B$. The rows
need no individual assignments. Repeat each of the $r$
packets $l\ge1$ times, requiring $lr+|D\cap N_H[E]|\le p$
for each and $lr\le p$. For $s_H(X)>q$, replace $t-q$ in
(1) by
$$
                       g=\min(l,s_H(X)-q).
$$
Indeed install $p+g$ sites in total. With a full site used
an excess can miss fewer than $g$ sites, so it uses every
packet type. Restoring a largest safe subset of $X$ after
dropping at most $q$ points gives the contradiction. The
packet-only case pays for all $lr$ copies as before.

Here is an order consequence. Suppose $c$ is at or below a
least failing cap, $|H|=L(c)-p$, and use $b,U,Z,P(x)$ from
[LightLinks §§1–2](LightLinks.md). Let $B\subseteq Z$ admit
a wiring as in §1 with $|Y|<l$. Put $a=q+|Y|$ and fix $j>a$ with
$$
                   l(3j+\lfloor j^2/4\rfloor)\le b .
$$
Then
$$
 \boxed{\quad
 |\{x\in U:N_H(x)\cap Z\subseteq B,\quad
               P(x)\le b^2/(16l^2j^2)\}|\le M(a).\quad}           \tag{3}
$$
The original safe rank of $B$ can exceed $a$. If the count is larger, smaller-cap comparison gives
a safe $X$ of size $a+1$ there ($a<c$ since $j\le b$).
With $t=|X|$ the LightLinks load satisfies
$W\le b^2/(16l^2t)$ by summing the individual truncated loads.
Use its four packet types. The packet count before repetition
is at most
$3t+e_H(X)+2\sqrt{tW}+2W/b$, so $lr\le2b$ since
$e_H(X)\le t^2/4$. The omission cost is at most $2b$ and
the packets avoid $B$. They give the required restoration
because all heavy neighbours of $X$ lie in $B$.

Consequently $g=|Y|+1$, contradicting full order.

## 2. Choosing the wiring and pricing physical tips

Fix a triangle-free template $Q$ of order $N\ge |B|$ with
$\alpha(Q)\le q$. For instance take $N=M(q)$ when that fits.
Let $Q^2$ join distinct points at distance at most two. Write
$d=\Delta(Q)\le q$ and $e=\Delta(Q^2)\le d^2$. For a placement,
inject $B$ into $Q$ and use on the surviving points of $B$
the induced template edges. Unused labels contribute no sites.

Here are all conflicts to remove.

* For each old edge within $B$ whose images have distance at
  most two, delete an endpoint.
* For each old vertex $v$ with two neighbours in $B$ mapped
  to a template edge, delete $v$.

These simultaneous deletions suffice. No installed edge
duplicates an old edge. A triangle using one new edge has
its old tip deleted. A triangle using two new edges loses
an end of its old edge. Three new edges cannot form a triangle.
Thus (1) applies. A common deletion can be cheaper still,
since deleting an endpoint also clears a path through a tip.

We can forbid some conflicts before making any payments.
Choose graphs $F,J$ on $B$. Require $F$-edges to avoid
$Q$-edges and $J$-edges to avoid $Q^2$-edges. For example
include all pairs of neighbours in $B$ of any protected tip
in $F$, and any protected old edges in $J$. Put
$$
             K=d\Delta(F)+e\Delta(J),\qquad R=N-1-2K.
$$
Suppose $R>0$.

**Placement lemma.** There is a legal injection. Uniformly
among legal injections, for every pair of distinct points
of $B$ the probabilities of mapping to an edge of $Q$ and
$Q^2$ are at most $d/R$ and $e/R$ respectively.

Pad to a bijection with isolated dummy points on the input
side. Choose one with fewest violated pairs. For a violated
pair $u,v$, swap the image of $u$ with that of some $w\ne v$.
At most $K$ choices are excluded by neighbours of $u$: for
each constraint the new image has to avoid the corresponding
neighbourhood of the other image. At most $K$ further choices
are excluded by possible conflicts at $w$: each neighbour of
the old image of $u$ in the relevant template graph has a
preimage with at most the corresponding input degree.
The pair $u,w$ itself keeps its status. A choice among the
remaining $R$ or more possibilities fixes $u,v$ without
creating any violation. This proves existence.

For either probability, start at every legal placement giving
the specified pair $u,v$ the indicated event. The same swaps,
allowing the identity $w=u$ but excluding $w=v$, give at
least $R$ legal moves per starting placement. Each ending
placement has at most $d$ or $e$ reverse choices since the
image at $w$ must be a neighbour of the fixed image of $v$
in the relevant graph. Counting moves proves the claim.
This uses no independence of conflicts.

### One bill for protected and paid paths

Assign each edge of $H[B]-J$ to one endpoint. For every
$v\in V(H)$ let $a_v$ count its assigned edges and $b_v$ the
pairs in $N_H(v)\cap B$ outside $F\cup J$. (Here subtraction
of graphs removes edges only.) Delete $v$ once if any of its
assigned or tip events occurs. The expected deletion size is
at most
$$
               P=\sum_{v\in V(H)}
                   \min\{1,(e a_v+d b_v)/R\}.                     \tag{4}
$$
The placement lemma and a union bound at each physical point
give this directly. Thus in (1) one may use $\lfloor P\rfloor$
in place of $|Y|$. This remains true if a preliminary deletion
has been paid and the graphs and events are recomputed on the
survivors, adding back that deletion's cost. In particular the
order gain test works even when a single remaining vertex
lies on quadratically many offending paths.

For independent $B$, put $J=\varnothing$ and choose any
collection of tips to protect. If their neighbour pairs form
a graph $F$ with $2q\Delta(F)<M(q)-1$, then, for $|B|\le M(q)$,
one may use $R=M(q)-1-2q\Delta(F)$ and $d=q$ as conservative
bounds in (4). At $|H|=L(c)-p$ this gives
$$
 t-q\le \sum_{v\in V(H)}
       \min\{1,q\,|\tbinom{N_H(v)\cap B}{2}-E(F)|/R\}.             \tag{5}
$$
In particular **after any deletion of fewer than $t-q$ points**
the union of *all* surviving tip pairs on surviving $B$ must
have maximum degree at least $(M(q)-1)/(2q)$, for $1\le q<t$.
Otherwise protect every surviving tip after paying for that
deletion. In this assertion $M(q)\ge |B|$ is still required.
For $q$ proportional to $t$ this is an order-$t/\log t$
local degree requirement by the [Ramsey growth estimate used
in RankLoss](RankLoss.md). It concerns distinct other heavy
points reachable through common tips.

### More than one template

One can partition $B$ arbitrarily, put a separate template
on each part and sum their independence caps. Even old edges
between parts need no direct-edge charge. Two new edges of a
triangle would belong to the same part. All old vertices must
still be considered as tips for every part, including points of
other parts. For part $i$ compute $a_{vi},b_{vi},e_i,d_i,R_i$
as above. The payment becomes
$$
       \sum_v\min\left\{1,\sum_i
               (e_i a_{vi}+d_i b_{vi})/R_i\right\}.
$$
Take the placements on the same old graph, then delete the
union of physical charges. Thus partitioning into independent
parts can eliminate all direct-edge charges.

## 3. A separation with unbounded gain

Let $t$ grow, $p=4t$, $q=\lfloor t/2\rfloor$, $N=M(q)$
and $m=\lfloor N/(4t)\rfloor$. Then $m$ grows without bound
even by the elementary superlinear estimate in
[ContactTables §4](ContactTables.md). Take $m\ge2$.

Use $t$ owners $x_i$, each joined to its own group of $m$
independent heavy points. Write $B$ for their union. A single
point $u$ sees all of $B$. For each heavy point create $t+1$
private contacts, each joined to that point and to a personal
leaf. Also join $u$ to $p$ further leaves. Take $D$ to be all
the private contacts and these last $p$ leaves. There are no
other edges. This is a connected triangle-free host.

Put $a=|B|(t+1)$. The clear rank is $a+|B|$. Indeed taking
$u$ gives at most $t+1$ points among owners, heavy points
and $u$ together, while without $u$ the stars give at most
$|B|$. All personal leaves and $B$ attain the bound. The
full rank is $c=a+|B|+p$ by the same argument, using the
contact-leaf pairs and the $p$ further leaves. Thus $p$ full
sites are affordable.

Use one packet $\{x_i\}$ per owner, costing zero omissions.
All remaining blockers lie in $B$. Without any wiring, the
clear optimum consisting of $B$ and all personal leaves can
take **all** of these sites and every full site. The same
holds with any extra packets avoiding this optimum and with
full rows. Indeed under the LightLinks threshold $b=t$, all
heavy points exceed the weight cutoff and the light neighbours
of the owners are absent. The common matching obstruction is
real. Also, keeping $u$ prevents adding even a single bare
edge inside $B$ without changing old contacts.

Protect all owner tips. Their pairs are disjoint cliques of
order $m$, so $K\le q(m-1)$ and $R>0$. The only remaining
tip with multiple neighbours in $B$ is $u$. Thus (4) costs
at most one although $u$ supports $\binom{tm}{2}$ pairs.
Install the Ramsey edges and delete $u$. Relative to the
original host with $p$ full sites, (1) gains at least
$$
                             t-q-1
$$
points at the same cap. This is a separation for the named
opening below extremal order. It makes no claim that arbitrary
other openings fail there.

The missing step at full order is to find an affordable opening
and enough owners whose remaining blockers admit a wiring
within budget. Dense overlapping sets of tips or old heavy
edges may still defeat (4). The argument does not replace
the original graph by an independently chosen extremizer.

[Checks](heavy_wiring.py) verify the conditional placement
bounds, deletion rule, and small physical installations.
