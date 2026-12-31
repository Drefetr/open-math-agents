# How many deletion patterns can admit the outsiders?

**Result.** Take a four-clique-free graph of safe rank at most $C$, and any originally safe $S$ of size $C-a$. For a menu of $p$ subsets of $S$, each of size at most $b$, let $Y$ consist of outsiders that can enter $S$ after deleting some one menu item. For $1\le b\le\sqrt C$ and sufficiently large $C$,
$$
 \boxed{|Y|=O\left(\frac{aC}{\log C}+\frac{b^2pC}{\log^2 C}\right).} \tag{1}
$$
The constant is absolute. Safety always refers to the same original triangles and bare edges. The menu can depend on the graph and on $S$.

At order $n\ge M(C)$, if $a=o(C)$, admitting a positive fraction requires $b^2p=\Omega(C\log C)$. In particular after setting aside any $o(C)$ points of **one given maximum**, all but $o(n)$ outsiders still have two disjoint whole blockers in the remainder. Section 3 controls reuse across those assignments. This strengthens the [single-swap argument](StrictRequests.md) in the presence of a common deletion. For zero deletion the earlier exact two-entrant bound is better.

## 1. Groups and their internal edges

Assign each $y\in Y$ to one successful pattern $P_i$, making disjoint groups $Y_i$. For any set $J$ of indices,
$$
 \alpha\left(G\left[\bigcup_{i\in J}Y_i\right]\right)
 \le a+\left|\bigcup_{i\in J}P_i\right|\le a+b|J|. \tag{2}
$$
Indeed after removing the union every independent subset of these groups can enter at once. No conflict uses two independent vertices.

Write $f(d)=c\log(d+2)/(d+1)$ with the absolute constant from [Davies et al., Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5), the same preprint input as in [TriangleCores](TriangleCores.md). An induced subgraph of average degree $d$ has independence number at least its order times $f(d)$. This function is decreasing and convex. The maximum degree is at most $C$ by neighbourhood safety.

For any positive integer $r$, separate groups of size greater than $C/r$ from the rest. Let $H,L$ be the numbers of vertices in the large and small groups respectively. Large groups number at most $rH/C$, so
$$
             f(C)H\le a+brH/C. \tag{3}
$$

Put each small group intact into one of $r$ bins, independently and uniformly. Internal edges of groups contribute at most $LC/(2r)$ edges in total. Edges joining groups contribute in expectation at most $LC/(2r)$ within bins. Fix a placement attaining the bound on the sum. Thus the order-weighted average of the bin average degrees is at most $2C/r$ when $L>0$. By convexity and (2) summed over bins,
$$
             f(2C/r)L\le ra+bp. \tag{4}
$$
Empty bins need no independence estimate. Keeping a group intact is essential to spending its pattern only once.

## 2. Choosing the scale

For $r\le\sqrt C$ we have $f(2C/r)\ge c' r\log C/C$ for an absolute $c'>0$. If $b\le C f(C)/4$, choose
$r=\lfloor C f(C)/(2b)\rfloor$. For large $C$ this is at most $\sqrt C$ and of order $(\log C)/b$. Absorb the last term in (3) to get $H\le2a/f(C)$. Substitution in (4) proves (1). If $b>C f(C)/4$, simply use $f(C)|Y|\le a+bp$ from (2), since $b=\Omega(\log C)$ in this case. In fact this last argument allows all larger $b$ as well.

The [Ramsey lower bound](https://arxiv.org/abs/1302.6279) gives $n=\Omega(C^2/\log C)$ at the stated order. Dividing (1) by this scale proves the menu claim. For example, if a positive fraction can enter after at most two further deletions, **any** chosen certificates for them must use $\Omega(C\log C)$ different two-point patterns, even allowing all singleton patterns and the empty pattern for free.

## 3. Two whole blockers with bounded reuse in the same safe set

For an outsider $y$ a blocker is a singleton bare neighbour in $S$ or a pair in $S$ making a triangle at $y$. There are no two disjoint blockers precisely when the empty pattern or a singleton suffices for entry. Indeed a nonempty pairwise intersecting list has a common point. A singleton forces it, and otherwise the only obstruction would be three pairs forming a triangle in the link, forbidden by four-clique exclusion.

Fix any integer load limit $D\ge1$. Process the outsiders in any order. Whenever possible give a label two disjoint blockers avoiding every point already used $D$ times. Charge all their points. Let $Q$ be the final saturated set. Then $|Q|\le4n/D$. Every failed label still lacks two disjoint blockers on $S-Q$, since available points only disappear. Apply (1) there with $b=1$, $p\le C+1$. At Ramsey order the number of failures divided by $n$ is
$$
 O\left(\frac aC+\frac{n}{DC}+\frac1{\log C}\right). \tag{5}
$$
In particular, for any fixed error fraction and $a=o(C)$, a sufficiently large constant times $n/C$ suffices as point load. This order is necessary for a positive fraction by counting. The argument charges both points of every triangle blocker and works for any initial choice of a maximum, including either maximum from any actual edge-erasure witness. No peeling is required.

For any fixed number of prescribed maxima, run the construction on each with correspondingly smaller error. The intersection of the successful outsider sets still contains all but the requested error fraction and the maxima themselves. Within every positive fraction of the original graph one may therefore first restrict to successful labels and then apply [the tripartite packing alternative](TriangleCores.md) there. All labels of the resulting blocks have their certificates on each prescribed maximum. A repeated label reuses its certificate, so (5) counts labels, not block occurrences.

**Remaining gap.** A label's two blockers are disjoint from one another. Different labels may share points, even inside one independent side of a block. The load guarantee concerns all labels together and gives no factor-two exchange inequality for arbitrary subsets. The [layered assignment](BlockLoads.md) has disjointness within batches but uses different safe sets. Neither result forces a cap-preserving enlargement.

[Checks](pattern_crowding.py) test the simultaneous exchange, intact bin edge bills, singleton equivalence and final saturation certificate on small graphs. The general bound is a paper proof conditional on the stated independence input.
