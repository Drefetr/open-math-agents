# Paying for new triangles at exact maxima

After deleting one marked vertex, one need only destroy the intrinsic maxima **through a chosen anchor**. There is a budget for adding marked edges before restoring order. The new triangles can pay even at diameter two, where there are no bare additions. The mark charge for the final site can be computed **before** the additions, including when their ends use the anchor.

## 1. A conditional recovery

Take a four-clique-free graph $G$ of safe rank at most $C$. A safe set omits bare edges and triangles. Write $m$ for the number of marked edges (edges in triangles). Remove one marked vertex $v$ to get $H$, with
$$
               \ell=m(G)-m(H)>0.
$$
One can also use any graph $H$ on the remaining points with every safe set safe in the original graph, recalculating $\ell$. This includes arbitrary preliminary bare additions. Fix an anchor $i$ in $H$.

Use a row $R\subseteq N_H(i)$ containing all bare neighbours of $i$. Let $c(R)$ count its nonisolated points in $H[R]$. Require that for every independent subset $A$ of those nonisolated points,
$$
          H[A\cup (N_H(i)-R)]\text{ has vertex cover number at most one}.
                                                                  \tag{1}
$$
This is the one-omission test of [MarkedRequests](MarkedRequests.md). The full neighbourhood works. So does omitting any one marked neighbour. If the link is bipartite, take its isolates and one shore of each other component at zero cost. Let $c_i$ be the minimum cost in (1).

If an extra site is attached just to $R$, every old edge inside the row already had tip $i$. The graph stays four-clique-free and the new site costs $c(R)$ marks. Any safe $(C+1)$-set uses the site with an old maximum $T$. If $i$ is absent, insertion of $i$ into $T$ costs at most one selected neighbour by (1), since selected points in the row avoid its isolates and induce no edges there. This gives a maximum through $i$.

Let $F$ be new edges in $H$ such that $K=H+F$ is four-clique-free and no bare edge of $H$ becomes marked. Write $p=m(K)-m(H)$. Say $F$ hits a set if it contains a new bare edge or a new triangle there, evaluated in $K$.

**Recovery theorem.** If $F$ hits every intrinsic maximum of $H$ through $i$, the old order is recoverable at cap $C$ with at most $m(H)+p+c_i(K)$ marks. Here $c_i(K)$ denotes the minimum cost of (1) computed in $K$. Thus at minimum marks one must have
$$
                       p+c_i(K)\ge\ell.                              \tag{2}
$$

Indeed every safe set in $K$ was safe in $H$, so $K$ has no maximum of size $C$ through $i$. Apply the site argument in $K$. This is a strict descent whenever (2) fails.

## 2. Freezing the old row for an entire star

Put $z_i$ equal to the number of vertices in the **nonbipartite components** of the link in $H$. Take as $R$ the isolates, one shore of each nontrivial bipartite component and the whole of every other component. This is a row of cost $z_i$ with zero omissions in (1). If
$$
                      F[R]=\varnothing,                             \tag{3}
$$
then we can replace $c_i(K)$ by $z_i$ in (2), even if the new link is far from bipartite. Indeed attach the site using this old row. Its graph has not changed. In an excess the old part is a maximum of $K$ and hence of $H$. It must already contain $i$, since otherwise $i$ inserts for free **in $H$**, contradicting its cap. No exchange in the updated link is being assumed.

In particular take any set $A$ of nonneighbours other than $i$ and add the star $iA$. Condition (3) is automatic. Write $L=N_H(i)$ and $B$ for the original bare neighbours of $i$. The exact legality conditions for this monotone addition are

* $H[L\cup A]$ is triangle-free with every internal edge marked in $H$,
* $B$ stays isolated there.

These exclude exactly the new four-cliques and the triangles using old bare edges. The price $p$ is the number of nonisolated points of $A$ there. For a maximum through $i$, a hit is precisely an isolate in $A$ selected or a selected edge of $H[L\cup A]$ touching $A$. In particular two contacts that would each be bare separately may together pay by a triangle. This test permits unbounded star size without charging the new marked contacts again for the copy.

For arbitrary $F$, a precomputed upper bound for the bill in (2) is
$$
       p+\max(0,g_H(i)+d_F(i)-1),                                   \tag{4}
$$
where $g_H(i)$ is marked degree. Indeed the new marked degree is at most $g_H(i)+d_F(i)$ and one marked neighbour can be omitted. For a matching avoiding $i$ this leaves $\ell-\max(0,g_H(i)-1)-1$ marks for additions. At a maximum marked degree deletion this is nonnegative for every anchor. At a neighbour of $v$ on a marked edge it is positive if $g_H(i)>0$. The exact tests above can leave much more room.

## 3. Simultaneous choice by fractional coverage

Here is a symbolic sufficient test for a matching of new marked edges. One may first install any compatible bare edges, taking the result as $H$. A candidate $xy$ is a nonedge with a nonempty independent common neighbourhood, all contacts from $x,y$ to that neighbourhood marked. It hits $T$ if $x,y$ and some common neighbour belong to $T$. Exclude pairs touching $i$ if using the matching price in (4) with $d_F(i)=0$.

Two candidates conflict when they meet or when **all four** edges between their endpoint pairs already exist. These are the only obstructions. In a matching every new triangle has exactly one new edge, so old bare edges stay bare. A new four-clique would use one new edge with adjacent common neighbours or two opposite new edges. The cost is exactly the matching size. In particular mixed choices cannot be inferred just from disjoint endpoints.

Give candidates weights $w_e\ge0$ covering the maxima through $i$ to weight at least one each. Let $W=\sum w_e$ and let $L$ be the largest total weight in a closed conflict neighbourhood. Suppose there are $q\ge1$ maxima through $i$. For any positive integer $s$ funded by (4) with strict inequality to $\ell$, it is impossible in a minimum-marked graph that
$$
         (s-1)L<1,\qquad
         q\prod_{j=0}^{s-1}\left(1-\frac{1-jL}{W}\right)<1.        \tag{5}
$$
For a matching allowed to touch $i$, budget $d_F(i)\le1$ in (4). Alternatively use the zero-omission row of Section 2 with candidates satisfying (3) and budget $s+z_i<\ell$.

Indeed after $j$ choices at least $1-jL$ covering weight survives on every unhit maximum. Averaging over remaining candidates hits at least the fraction $(1-jL)/W$ of the remaining list in one compatible step. Stop when the list empties. The product forces it empty within the budget. This argument pays once for an edge that closes triangles in many maxima and uses no deeper selections.

For a finite alternative with no weights, if each of the $q$ maxima has a list of $q$ eligible edges **from one mutually compatible pool**, assign distinct edges by greedy choice when $q$ marks are funded. Even one common candidate suffices if it hits the entire family.

## 4. A diameter-two control

Take a square on $0,1,2,3$ in cyclic order. Add tips $4+j$ seeing $j,j+1$ (indices modulo four), and edges $46,57$. Double vertex $2$ by an independent false twin. Finally replace each of these nine vertices by an independent class of size $t\ge1$, lifting edges completely. Equivalently the original eight weights are $t(1,1,2,1,1,1,1,1)$.

The graph is four-clique-free and has diameter two. The only bare edges before expansion are $46,57$. A maximum takes whole classes, since adding another twin of a selected point cannot introduce a conflict. Its rank is $6t$ with precisely the three maximum patterns
$$
                    01267,\qquad 02345,\qquad 12347.
$$
Indeed with at most one tip the weight in units of $t$ is at most five, since a selected tip costs a square point. Two tips must be consecutive and cost at least their shared square point, with equality at six only by omitting that one point of weight one. Thus every vertex belongs to a maximum.

Use any anchor in class $0$. Its neighbours are classes $1,3,4,7$ with only the two link edges $14,37$ at class level. The independent row of classes $4,3$ has zero cost and needs zero omissions. Insert a **single physical edge** from class $0$ to class $2$. Its common neighbours are exactly classes $1,3$, independent with all contacts marked. Both maxima through the anchor are hit, each at a different common-neighbour class. The third survives. The anchor row is unchanged, so adding the site gains one vertex at cap $6t$ for one extra mark. With no chord the same site can join $01267$, and there is no distance-three pair anywhere for a bare addition.

This control is below Ramsey order. It separates the operation from bare additions on the unchanged host for that fixed row. A different row, classes $1,3$, already hits every maximum without the chord. At an actual maximum-order minimum-marked first failure, take $H=G-v$ in (2). The obstruction left is an anchor family without an affordable compatible cover, possibly with no eligible chords at all. [Checks](marked_chords.py) test the construction and the simultaneous conflict rule. No universal existence theorem is claimed.
