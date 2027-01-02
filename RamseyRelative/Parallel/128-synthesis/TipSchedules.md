# Common-tip tests on one simultaneous return

[SupportedOpposites](SupportedOpposites.md) uses one independent intersection. Here the common neighbourhood may contain edges and arbitrarily many shared bare contacts. Different pairs of copies can test different independent parts. A single safe set must pass all but a deficit-dependent number of the tests.

## A joint bound

Let $H$ be four-clique-free of safe cap at most $C$ and order $L(C)-k$, where $L(C)$ is the maximum possible order. This includes any intrinsic remainder after deleting $k$ vertices of one maximum-order graph. Below the least failure use $L(C)=M(C)$. Safety in each graph excludes its bare edges and triangles.

Fix **nonadjacent** $x,y$. Write $K=N(x)\cap N(y)$, $t=|K|$, and $D$ for the points of $K$ whose edges to both pivots have triangle support in $H$. Put
$$
 d_i=C-\max_{S\ni i}|S|,\qquad a=C-\max_{S\supseteq\{x,y\}}|S|
$$
over intrinsic safe sets. Assume $d_x+d_y\ge k+1$. Each $d_i\le k$ by installing $k+1$ independent copies on the full neighbourhood. Any excess using copies projects to an old safe set through $i$ of size at least $C-k$ by retaining the old part and inserting $i$ if missing. Likewise $a\le k$ by splitting those copies between the two pivots with positive counts at most $d_i$ and no joins. An excess must use both sides and both insertions coexist.

Choose $p\ge1$ and reserve counts $r_i\ge0$ with
$$
 r_x+r_y+2p=k+1,\qquad r_i+p\le d_i .
$$
For each $j=1,\ldots,p$ partition $K$ into $D_j,O_{xj},O_{yj}$ with $D_j$ independent, possibly empty. Require
$$
 |O_{ij}|+|\{z\in D_j:iz\text{ is bare in }H\}|\le r_i+1. \tag{1}
$$
Then **one** safe $S$ of $H$ through both pivots satisfies
$$
 \boxed{ C-|S|+\#\{j:D_j=\varnothing\text{ or }S\cap D_j\ne\varnothing\}\le k. } \tag{2}
$$

Install $r_i$ independent full copies at $i$ and one active copy on $N(i)-O_{ij}$ for each $j$. Join opposite active copies of equal index only. Each row is a subset of a neighbourhood, hence safe. Each joined intersection is exactly $D_j$, so the output is four-clique-free and old statuses persist by [the site rule](SupportedOpposites.md). Its order forces an excess.

Write $T$ for its old part, $u_i$ for missing reserves and $m_i$ for missing active copies. On any occupied side we can restore $i$ at net loss at most $u_i$. If already present do nothing. A selected full reserve allows free insertion. Otherwise choose any selected active copy. Drop from $T$ its omitted contacts and any originally bare neighbours of $i$ in $D_j$. Every remaining bare neighbour would be bare at that copy too, and any remaining pair completing a triangle with $i$ completes one with the copy. Thus insertion works and costs at most $r_i+1$ deletions less one insertion, with $u_i=r_i$.

A single occupied side would now give size at least $C+1-(r_i+p)+m_i>C-d_i$. Both are occupied. Since the pivots are nonadjacent the restorations coexist, giving
$$
 |S|\ge |T|-u_x-u_y\ge C-k+m_x+m_y .
$$
Every fully selected pair requires nonempty $D_j$ and excludes all of it from $T$, hence also from $S$. Distinct failed tests cost distinct missing active copies. This proves (2).

## Covering the possible tips

Take $p\le\min(d_x,d_y)$ with $2p\le k+1$. For an arbitrary list of independent subsets $D_j\subseteq D$, it suffices that
$$
 t-\min_j|D_j|\le k+3-2p. \tag{3}
$$
Indeed fill $k+1-2p$ reserves within the capacities $d_i-p$, then split each complement within the two allowances $r_i+1$. This pays even for common bare points, which are assigned to omissions. Every safe set through the pivots meets $K$ only in $D$.

If each point of $D$ occurs in at least $k-a+1$ tests, (2) gives **one safe set of size at least $C-k$ through both pivots avoiding all of $K$**. One may substitute $\max(d_x,d_y)$ or any lower bound for $a$. For example repeat each class of a proper colouring of $H[D]$ that many times if the resulting list fits (3) and the copy counts. In general the same witness meets at most $k-a$ listed groups. If there is no such avoiding return, every feasible list must leave some possible tip covered at most $k-a$ times. When $D$ is empty the unjoined argument already gives avoidance.

This is also an order construction without the extremal hypothesis. At any trial budget $k$, if the displayed schedule exists and no $S$ satisfies (2), the installation gains $k+1$ vertices at unchanged cap.

## Two tests can be necessary on the same rows

Take two independent shores $A,B$ of size $s\ge3$, complete to each other. Both pivots see both shores and $l\ge1$ common independent bare neighbours. Add $m\ge4$ private leaves at $x$. For each shore give it a helper adjacent to the whole shore and to $x$, with two private leaves at that helper. There are no further edges. This is four-clique-free. The helpers keep the shortened contacts supported even with the joins switched off.

In all the old maxima considered below, a helper is excluded by replacing it with its two leaves. Without either pivot one can take both shores, all bare neighbours and all four helper leaves. With either pivot at most one shore can be used, and the bare contacts to that pivot are lost. Consequently
$$
 C=2s+l+m+4,\quad d_x=a=s+l+m-2,\quad d_y=s+l-1 .
$$
Use the **trial** budget $k=a$, two tests $A,B$, $r_x=k-3,r_y=0$. Each active $x$ copy omits the other shore and the common bare neighbours, costing $s+l\le r_x+1$. Both $y$ copies are full. Avoidance through both pivots gives at most six points, below $C-k=s+6$. Thus both joins together preserve cap.

With either join missing, take both old pivots, the shore of that missing test, the four helper leaves and **every** site. This is safe of size $C+1$. Each retained active contact to that shore still has support from a helper or the other shore. In fact even allowing arbitrary opposite joins on these rows, a full $x$ reserve cannot join a full $y$ copy because their intersection contains an edge. If all joins use just one shore the other shore still witnesses excess. This separates the mechanisms for unbounded adjacent tip sets and unbounded shared bare counts. The trial budget makes no claim about the distance of this control from Ramsey order.

[Checks](tip_schedules.py) verify the restoration accounting on small hosts and compute the control ranks on independent twin classes. The theorem is conditional. Existence of an affordable list excluding every joint witness in a least failure remains open.
