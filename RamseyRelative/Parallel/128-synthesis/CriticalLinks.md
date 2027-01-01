# Critical lost edges must meet competing returns

This gives a structural alternative **in one maximum-order first
failure**. It starts with the intrinsic drop, with no bound on the
number, overlap or degree of lost edges. At a funded opening, a
failed repair forces one exterior selection with many missed
triangle contacts at one label. Each contact can be matched at
its selected endpoint to a distinct protected edge. Each protected
edge has its own private selection of exact size $C-d+1$.
The same statement survives successive common deletions, giving
disjoint triples at distinct labels.

In particular, merely making many exterior pairs bare when the
packet disappears cannot account for the obstruction. Both ends
of the relevant pairs must also participate in triangles with
other tips. Section 4 gives the specialization when **only the
packet itself** is opened. No further cut is required there.

## 1. A single test

Use a four-clique-free $G$ with safe rank $C$. Safety excludes
bare edges and triangles. Let $P$ be an independent packet of
$m$ labels. Open $P$ and a disjoint set $R$. Assume the intrinsic
rank of $E=G-(P\cup R)$ is at most $C-d$, where
$d=r+t\le C$, $r\ge1$, $t\ge0$. Assume every originally safe
selection containing $l\ge2$ labels has deficit at least $q(l-1)$,
where $q\ge1$ is an integer and
$$
                     \eta=q-2(r-1)-t\ge0.
$$
Write $M(i)$ for maximum triangle-free order at independence cap
$i$ and $\Delta_t=M(C)-M(C-t)$, including $\Delta_0=0$. Define
$$
            B=m(r-1)+M(r)-r+\Delta_t-|R|.                         \tag{1}
$$
We seek strict funding. One may discard $j$ labels from recall,
leaving a nonempty set $A$, and permanently delete a further
$Z\subseteq V(E)$, provided
$$
                        rj+|Z|< B.                                \tag{2}
$$
Write $V=V(E)-Z$ and $H=G[V\cup A]$. All witnesses in this test
are taken in this one induced graph or in the single installation
below. The second round need not use the same witnesses.

Inside $V$ choose any inclusion-minimal family $F$ of edges
supported in $H$ but bare in $G[V]$ such that
$$
     |U|\le C-d\quad\text{for every $H$-safe $U\subseteq V$
                    containing no complete edge of $F$.}         \tag{3}
$$
The full list works by intrinsic monotonicity. For every $e\in F$
there exists an $H$-safe $T_e\subseteq V$ of size **exactly**
$C-d+1$ containing $e$ and no other edge of $F$. Indeed remove
the requirement on $e$ and use minimality. Deleting either
endpoint then satisfies (3). Every tip in $H$ of $e$ belongs to
$A$. These private selections need not be safe in $G[V]$.

At $x\in A$ take its link on exterior neighbours in $V$. Let
$S_x$ consist of its edges outside $F$ having a tip in $H$
other than $x$, and $W_x$ their endpoints. Put
$$
                       F_x=F[W_x].
$$
Choose any minimum vertex cover $J_x$ of $F_x$. The representative
row at $x$ contains its bare neighbours in $H$ and $W_x-J_x$.
A bare neighbour is isolated in the link. Thus no row contains
both ends of an edge of $F$. This is a smaller test than charging
all of $F$ at each label.

## 2. Funded output or one simultaneous obstruction

Use [shared anchors](PacketAnchors.md) at $r$ independent points
of a triangle-free extremizer of order $M(r)$. Each anchor stands
for one representative per label of $A$ on the row just specified.
All representatives are independent and inherit the anchor's
template neighbours. Nonanchors have no exterior contacts.
Template edges are bare, all remaining triangles project into
$H$, and there is no four-clique. The net order loss is
$$
        m+|R|+|Z|-r(m-j)-M(r)+r
                 =\Delta_t-B+rj+|Z|<\Delta_t .                   \tag{4}
$$
Thus at $t=0$ order strictly increases, and at $t>0$ the bill
is strictly below the exact smaller-cap difference, provided
the cap is at most $C-t$.

Otherwise take an actual safe selection of size $C-t+1$ in
this installation. Its exterior part $U$ is $H$-safe and
avoids $F$, which stays bare. If there are $l$ distinct represented
labels, the number of selected new points is at most $rl$ for
$l\ge1$. Indeed using $a$ anchors gives at most $al+r-a$.
For zero labels at most $r$ new points occur. Hence $l\ge2$ by
(3), and $|U|\ge C-t+1-rl$.

For each represented $x$ let $D_x$ be the edges of its link
inside $U$. Every such edge is outside $F$ and has a tip in
the installation since $U$ was selected. That tip cannot be
any copy of $x$ because all copies have the **same** row and
one was selected. The tip therefore projects to a different
tip in $H$. Thus $D_x\subseteq S_x$. Every edge of $D_x$ meets
$J_x$ since retaining both ends in the row would create a
selected triangle. No bare neighbour in $H$ of $x$ is selected.

With $\tau$ denoting vertex cover number, we obtain
$$
 \sum_x\tau(D_x)\ \ge\
 \tau\left(\bigcup_x D_x\right)
 \ \ge\ q(l-1)+1-t-(r-1)l
 \ \ge\ (\eta+1)l/2 .                                             \tag{5}
$$
Indeed remove a minimum cover of the union from $U$ and return
all $l$ labels in $H$. The result is safe there and hence in
$G$, so the packet price applies. The last inequality is equality
at $l=2$ and follows for larger $l$ since $q+t\ge1$.

Consequently there is a single represented $x$ with
$\tau(D_x)\ge\lceil(\eta+1)/2\rceil$. The following conclusions
hold together for this $x$ and $U$.

* At least $\lceil(\eta+1)/2\rceil$ different points $v$ of
  $U\cap J_x$ incident to $D_x$ can be matched along $F_x$
  to distinct $w\notin U$.
* There are at least $b_*=\lceil(\eta+1)/4\rceil$ vertex-disjoint
  triples $(u,v,w)$ with $uv\in D_x$ and $vw\in F_x$.
  Thus $u,v$ occur together in $U$ and $v,w$ together in the
  private $T_{vw}$. All three are adjacent to $x$. Edge $uv$
  has a second tip in the installation. Also $w$ lies on an
  edge of $S_x$ with a second tip in $H$. These extra witnesses
  need not be disjoint. The private selections for different
  triples are distinct by their intersections with $F$.

**Matching proof.** The set $U\cap J_x$ is independent in $F_x$.
For any subset $I$ of it, replacing $I$ in $J_x$ by all its
$F_x$-neighbours outside $J_x$ leaves a cover. Minimum cardinality
therefore gives Hall's inequalities. All matched neighbours lie
outside $U$ by (3)'s avoidance condition. This proves the first
claim since the incident points cover $D_x$. Take a maximal
matching in $D_x$. Its endpoints form a cover, so it has at
least $\lceil\tau(D_x)/2\rceil$ edges. On each choose one end
$v$ in $J_x$ and use the same Hall matching. This proves the
second claim. In particular the two edges at $v$ have different
roles even though both are in the original link. The third edge
at $w$ cannot return to $u$ by triangle freeness of the link.

## 3. Paying for many labels together

At a [maximum-order first failure](DistanceRecovery.md), the
output in (4) cannot meet its cap. For any $1\le b\le b_*$
and $B>0$ one can therefore take
$$
           \min\{m,\lceil B/(r+3b)\rceil\}                         \tag{6}
$$
distinct labels with $b$ disjoint triples each, **all triple
vertices distinct across the labels**. Start with $A=P,Z=\varnothing$.
After extracting $b$ triples discard that label from recall and
add the $3b$ vertices to $Z$. Before each required round (2)
holds. Recompute $H,F$ and the rows. Every centre edge $vw$
is bare in the then current exterior. It may have had a tip
deleted in an earlier round. To require all centre edges bare
already in $E$, one can instead freeze $H=G[V(E)\cup P]$ and
its minimal $F$ from the outset, using the original $F,S_x$
restricted to surviving exterior points and recomputing the
covers. The proof still works since every surviving projection
is safe in this frozen $H$. In this version the private
selections stay fixed but can use earlier deletions, and the
second tip at the far end can also be an earlier deletion.

Conversely if the packing fails the procedure encounters a
funded output. This gives a recovery test, with no thresholds
on the total degree or number of activated supports.

## 4. Opening the packet alone

Take $R=\varnothing$, $t=0$, $q\ge2$. If opening $P$ loses
even one intrinsic rank, take $r=1$ and $B=1$. Every minimal
family $F$ in (3) must contain a matching of size at least
$\lceil(q+1)/2\rceil$ whose edges all share a label as a tip,
each with one endpoint on the **same** exterior selection and
a private original maximum on its two endpoints. In particular
the obstruction must persist even if there are arbitrarily
many irrelevant lost supports elsewhere. If $P$ alone is
eligible, the theorem needs no assumption about finding an
additional affordable cut.

There is also an equal-order proof for the nonempty $F$ case
here. Omit the sole nonanchor and use the same rows, one copy
per label. Identify each copy with its label. This only removes
edges, and each member of $F$ loses its mark. If the cap holds
this is strict mark descent. Otherwise the proof of §2 still
applies since a single label together with the exterior has
size at most $C$. If $F$ is empty, the nonanchor construction
itself gains order since all $F_x$ are empty.

For a larger drop choose any $2\le r\le 1+q/2$ no greater
than the actual loss. Now $B\ge m(r-1)+r$ by disjoint edges.
For $q$ growing and $r=\Theta(q)$ with $r\le q/4$, (6) gives
$\Omega(m)$ labels with $\Omega(q)$ disjoint triples each.
At the scales $mq=\Theta(C)$ this is $\Omega(C)$ physical
triples, including $\Omega(C)$ different private selections
in the frozen version. The singleton packet price and the
intrinsic loss are hypotheses here. The argument does not
establish that [PacketOwners](PacketOwners.md) always supplies
both, or exclude a graph with the indicated obstruction.

## 5. Even the choice between minimum covers matters

Here is a control at arbitrary depth $d\ge2$. Take two nonadjacent
labels $x,y$. Give them the same neighbourhood consisting of $d$
disjoint paths on six vertices each, written $a,u,v,w,z,b$ in
order. Give $a,b$ a private leaf each. Give each path edge
except $vw$ a separate additional tip seeing just its endpoints
and its own leaf. There are no other contacts. This is
four-clique-free. There are six bare leaf edges per module.

With no label the rank is $C=10d$, attained by all leaves and
$u,v,w,z$ per module. With a label at most two of those four
can occur, by the path edges, so the packet has price $q=2d-2$.
Opening just the labels leaves rank $9d$ and the only lost
edges are the $d$ middle edges. All are necessary for (3), by
taking both middle points in one module and dropping one in
each other module from the label-free maximum.

Set $r=1,t=d-1$. All path points lie in both $W_x,W_y$.
Choose all $v$ for both covers. Then all leaves and $u,v,z$
per module accompany both representatives. In particular $u$
retains a tip at $a$ for its contact to either representative.
This exceeds the target $9d+1$ and gives all $d$ triples
$(u,v,w)$ at once, with separate private witnesses.

Instead choose all $v$ at $x$ and all $w$ at $y$. If both
representatives are taken, the nonanchor is excluded and
the first and last edges of $u,v,w,z$ are blocked by $y,x$ respectively. Thus at most
$8d+2$ points occur with both. With at most one representative
the exterior bound and template give at most $9d+1$.
The result gains one point and lowers the cap by $d-1$, so
$-1<\Delta_{d-1}$. This control is below Ramsey order. A
first failure has to resist **every** choice of minimum covers
on the same minimal $F$. Triples for one choice alone are insufficient.

[Checks](critical_links.py) test the rank witnesses, rows,
matching and order counts. No numerical endpoint is involved.
