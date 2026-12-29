# Matching transfers on the actual triangle support

Assume a minimum-marked first failure at $C\ge12$ with no weak edge. Use [Returns §2](Returns.md) for the rows, so $I_x$ is a maximum independent set of marked neighbours, $f_x=|I_x|$, $k_x=d_G(x)-f_x$ and $U_x=N_G[x]\setminus I_x$. Returning $x$ off $U_x$ gives $k_x\ge\Delta(C)\ge4$ by smaller-cap comparison.

Fix one closed triangle component $A$, use its vertex support $X$ of size $s$, and take only its edges for adjacency in this proof. The argument also works for any union of whole components. Write $L_x$ for the $A$-link at $x$. Every edge in the host between two $A$-neighbours of $x$ belongs to this link by closure. All triangle multiplicities on $A$ are the host multiplicities. Each nonempty link is triangle-free and nonbipartite by minimum marks (sign the spokes if bipartite). Hence $d_A(x)\ge5$, rising to eight when $D_A=0$. Indeed every vertex on a shortest odd cycle then needs a neighbour off that chordless cycle and any outside point sees at most half its vertices, rounded down.

Let $B$ consist of $A$-edges with $k_x+k_y>g=\Delta_2(C)$, and $\nu$ be its ordinary vertex matching number. Then

$$
 2s\le(C+2)\nu,\qquad 3s\le(C+11/2)\nu+D_A.
$$

All choices of $I_x$ use the full marked host as in 78. An arrow means $x\to y$ when $y\in I_x$. On $A$ set $O_x=I_x\cap N_A(x)$, $V_x=N_A(x)\setminus O_x$. A cheap edge is one outside $B$. On a cheap edge an arrow forces $k_x+k_y=g$, has no reverse arrow and propagates to every tip, i.e. $x\to y$ forces $y\to z$ for each tip $z$. On a cheap edge with no arrows,
$$n_0\ge n_2+1+g-k_x-k_y,$$
where the $n_i$ count tips in exactly $i$ of the two endpoint rows. These are 78 (1)–(2), including tightness of the arrow price since exactly one row point is repeated. Thus any all-cheap triangle has no arrows or is directed cyclically, with all three costs $g/2$ in the latter case.

Call $k_x=g/2$ middle. Each point with $2k_x\ge g$ has at least two incident $B$-edges. In fact each $n_0$ tip $w$ on a no-arrow cheap $xy$ at such a point forces $xw\in B$. If $xw$ were cheap, $x\to w$ gives $k_x+k_w=g$ and $w\to y$, making $yw$ mutual and thus expensive, contrary to $k_y\le k_x$. Now take an edge $yz$ in $V_x$ (otherwise bipartite). For each of $y$ and $z$, either the spoke itself is expensive or it is cheap with no arrow (a cheap incoming forces all link neighbours outgoing), hence gives an expensive spoke via an $n_0$ tip. These are distinct because the tips are in $O_x$ and a shared tip would make a $K_4$.

## Matching notation

By the [Tutte–Berge formula](https://www.cs.mcgill.ca/~ytamit/files/proof-tutte-berge.pdf) for the finite graph $B$ on $X$, choose $S$ of largest size realizing
$$
 \nu=|S|+\sum_F\lfloor |F|/2\rfloor,
$$
where $F$ runs through components of $B-S$. Every $F$ is odd, since moving one vertex of an even component into $S$ cannot increase the right side. In a nonsingleton $F$ every vertex has at least two $F$-neighbours, since moving the neighbour of a leaf into $S$ leaves that leaf isolated and also cannot increase the bound. Any independent set in $F$ has size at most $(|F|-1)/2$ when $|F|>1$, since one could otherwise move its complement into $S$. In particular the middle points in $F$ satisfy this bound. Components on three points are triangles.

Write $I$ for singleton vertices and $Y$ for the other vertices off $S$. Put $p_x=|S\cap N_A(x)|$ for $x\in I$. All its expensive spokes go to $S$. If $p_x\le1$, then $2k_x<g$ and $x$ sees no member of $I$. Indeed for a neighbour $y\in I$ some tip lies off $S$, giving an all-cheap triangle with no arrows since $x$ is not middle. Thus $n_2\ge1$, forcing at least two $n_0$ tips, necessarily in $S$ by the defect charge in Returns §2.

A singleton $x$ with $p_x\le1$ cannot see a triple component. At a proposed triple neighbour $y$, at most one tip $w$ outside $S$ gives an expensive $yw$, since the triple is a triangle and $x$ cannot see all three. If any tip $v$ outside $S$ gives a cheap $yv$, the all-cheap triangle $xyv$ has no arrows, forcing $n_2\ge1$, hence $n_0\ge2$. Both $n_0$ tips must be in $S$ or give an expensive $yw$. If no such $v$ exists there are still at least two tips. In either case the $S$ contact and a triple partner $t$ must both be tips. The same argument at $t$ forces the $S$ contact to be a tip of $xt$ too, a forbidden $K_4$.

## All multiplicities at least two

For $x\in I$ charge all its $S$ contacts. Only for $p_x\le1$ also charge its contacts in $Y$, with weight $1/4$ in triples and $2/5$ otherwise. Each $x$ receives at least two by $d_A(x)\ge5$ and the preceding exclusions. The charged $I$-neighbours of any $y$ in $Y$ form a host-independent set, since a host edge between them would be in $A$. Thus $y$ contributes at most $f_y\le C-\Delta\le C-4$ such contacts. Adding $2(|S|+|Y|)$ gives
$$
 2s\le(C+2)|S|+\sum_F\left(2|F|+(C-4)\sum_{y\in F}w_y\right),
$$
where henceforth the sum uses nonsingletons. Each summand is at most $(C+1)\lfloor |F|/2\rfloor$ by the two weights and $C\ge12$.

## Charging doubles

Write $D_x$ for the number of double $A$-spokes at $x$. Give every middle vertex of $Y$ weight $1/2$. Use the following weights on the other points of $Y$.

* Triples have weight $1/6$ per nonmiddle point.
* In a five-point $F$ with two middle vertices use $1/3$ per nonmiddle point.
* Elsewhere use $3/8$ per nonmiddle point.

The weights on each $F$ sum to at most $(|F|-1)/2$. For $|F|\ge7$ the bound is $(7|F|-1)/16$ by independence of middle vertices. Put $a_x$ equal to the number of $A$-arrows from $x$ to other members of $I$ minus the number from them to $x$, counting **only arrows between middle members of $I$**. Then
$$
 3\le p_x+\sum_{y\in Y\cap N_A(x)}w_y + a_x/2 + D_x/2. \tag{*}
$$
First consider $D_x=0$. This assumption is local to $x$, so $d_A(x)\ge8$ by the shortest odd cycle argument in its link. Every spoke at $x$ has three or more tips.

### At most one $S$ contact

Again $2k_x<g$, so $a_x=0$. For $p_x=1$ there is no triple contact. The other seven or more contacts in $Y$ each weigh at least $1/3$.

If $p_x=0$, each $y$ in the link has at least two expensive link neighbours. Either all its link edges are expensive or an all-cheap triangle forces two $n_0$ tips on $xy$, hence two expensive opposite edges. Thus $x$ cannot see a five-point $F$ with two middle vertices. Indeed $F\cap N_A(x)$ induces a triangle-free graph of minimum degree two in $B$, with four or five vertices. At four this is a square. At five it is a pentagon, since the bipartite case would have an independent triple and a pentagon has no allowable chord. In either case each such $y$ has exactly two expensive link neighbours. A third link neighbour gives $n_2\ge1$, while $n_0\le2$. Hence $k_y=g-k_x>g/2$ for every one of the four or five points, impossible. All eight or more $Y$ contacts therefore weigh at least $3/8$.

### Two $S$ contacts at a nonmiddle point

Here $a_x=0$. If $x$ has no $I$-neighbour its six or more $Y$ contacts of weight at least $1/6$ suffice. Otherwise on $xy$ to another singleton, some tip $z$ lies off $S$. The triangle is all-cheap and has no arrows. Thus $n_2\ge1$ and both $S$ contacts are $n_0$ tips. On $xz$ also $n_2\ge1$, and no tip is in $S$ by $K_4$-freeness. Each of at least two $n_0$ tips forces an expensive opposite edge at $z$, since its spoke from $x$ is cheap. Thus $z$ and these tips are in a single $Y$ component, which cannot be a triple since the tips are nonadjacent. Their combined weight is at least one. For larger $p_x$ nonmiddle points need no argument.

### Middle points

Here $p_x\ge2$. Every cheap arrow incident to $x$ joins middle vertices. Let $J$ comprise all cheap incoming neighbours at $x$, and write $q$ for the number of middle $Y$ neighbours. Put $t=|(S\cup Y_{\rm middle})\cap V_x|$. The set $J$ is independent and anticomplete to $V_x\setminus J$ by propagation. If nonempty it satisfies
$$
 |O_x|\ge |J|+2.
$$
Indeed $V_x$ contains an edge, so $J$ can take at least one more member of $V_x$. Equality of that enlarged size with $|O_x|$ would permit replacing $O_x$ inside the full $I_x$ by the enlargement (no host link edge crosses to a marked neighbour outside $A$). This would create mutual arrows on a cheap edge, forbidden for every choice of the independent rows. All outgoing neighbours outside $I$ belong to $S$ or are middle $Y$ vertices. Thus
$$
 a_x\ge2-p_x-q+t\quad(J\ne\varnothing).
$$
To prove (*) it suffices in this case to show $p_x+t+2\sum_{y\in Y\cap N_A(x),\,k_y\ne g/2}w_y\ge4$.

When $p_x=2$, take an edge $yz$ of $V_x$. Each endpoint outside $S$ has a cheap no-arrow spoke requiring an $n_0$ tip in $S$. If exactly one endpoint $y$ is outside $S$, only one $S$ contact is available as a tip in $O_x$, so $k_y=g/2$ and $n_2(xy)=0$. Also $y\notin I$ since then some tip off $S$ gives an all-cheap no-arrow triangle on $xy$. If both endpoints are outside $S$, they similarly require distinct tips, hence both are middle, making $yz$ cheap and giving the impossible $n_2(xy)\ge1$. Thus $t\ge2$, and at least one of the $S$ contacts lies in $V_x$. If $J=\varnothing$, then $|O_x|\ge3$ (the tips of any $A$-spoke are independent), with at most one outgoing $S$ contact. The other two outgoing contacts count in $q$ or in $a_x$, again sufficient.

When $p_x=3$ and $J\ne\varnothing$, $t\ge1$ suffices. Otherwise take an edge $yz$ in $V_x$. Neither endpoint is in $S$ or middle $Y$. If both are in $I$ then each needs two distinct $n_0$ tips in $S$ by the all-cheap triangle $xyz$. If just $y$ is in $I$, the same triangle is all-cheap so again both need two $S$ tips. If both are nonmiddle $Y$ they also need two each by strict cost slack on the cheap no-arrow spokes. Either way four $S$ contacts are needed, impossible. For $p_x\ge4$ the inequality already suffices, and when $J=\varnothing$, $a_x\ge0$ suffices at every $p_x\ge3$.

### Charging the exceptional singletons

At a middle point with $D_x>0$ the bound ignoring $D_x/2$ is at least two, since $p_x\ge2$ and if $J\ne\varnothing$ the same imbalance estimate gives at least $(2+p_x+t)/2$. With just one double we need $5/2$. Only $p_x=2$ needs attention. On the edge $yz$ in $V_x$ the case where both endpoints are outside $S$ is still impossible. Thus $t\ge1$ suffices if $J$ is nonempty, and otherwise there are at least three outgoing neighbours by another spoke, at most one of them in $S$.

Now take a nonmiddle point. With at least two doubles it suffices to get two, automatic except possibly for $p_x=0$ and $d_A(x)=5$, since for $p_x\le1$ all non-$S$ neighbours weigh at least $1/3$. At degree five all five spokes are double by the pentagon, paying the bound.

With exactly one double, $d_A(x)\ge7$ since all but at most one vertex of a shortest odd cycle need an outside neighbour. Thus $p_x=1$ suffices. At $p_x=2$, if there is an $I$-neighbour $y$ with $m(xy)\ge3$, the earlier nonmiddle argument applies unchanged. Otherwise at least four $Y$ contacts remain, each worth $1/6$, which suffices.

At $p_x=0$ all contacts are in $Y$. The only remaining case is degree seven, since $8/3>5/2$. If there is a contact in a five-point $F$ with two middle members, the earlier argument still gives a square or pentagon of expensive edges among the contacts there. Every participant with a nondouble spoke has $k_y>g/2$ by the same third-tip test. Thus it must be a square and at least one participant is middle. These four contacts pay at least $3/3+1/2$. The other three contacts each weigh at least $1/3$, enough. If no such $F$ is touched, seven contacts of weight at least $3/8$ suffice.

This proves (*). Sum over $I$. The arrows cancel, $\sum_{x\in I}D_x/2\le D_A$, $S$ sends at most $C$ per vertex and $Y$ sends at most $C-2$ contacts per vertex by internal minimum degree. A triple's total weight is at most $5/6$, so its coefficient after adding $3|Y|$ is at most $9+5(C-2)/6\le C+11/2$ for $C\ge12$. For $|F|\ge5$ use $3|F|/\lfloor |F|/2\rfloor\le15/2$. This gives
$$
 3s\le(C+3)|S|+\sum_F\left(3|F|+(C-2)\sum_{y\in F}w_y\right)+D_A\le(C+11/2)\nu+D_A.
$$

Only the real-host order returns and link nonbipartiteness have been used besides ordinary matching theory. There is no multiplicity claim on a reduced graph.
