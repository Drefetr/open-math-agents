# A signing at four bare edges

**Transfer.** In the reduced completed noncolourable branch with $34\le H\le41$, $a=25$, induced $e=20$ and $B=4$, at least **two** exterior vertices have marked degree at least eight. Both must be inactive lows. At $H=41$ discard this entire bare count for every record $(H,a,E,D,e,j)$ and every bit of $X$. At smaller $H$ discard only refinements with fewer than two such vertices. This is independent of the marked degrees of individual witnesses.

## Price with the exceptional vertex kept separate

Use the hypotheses and variable-exterior price transfer in [Transfer25](../../../../integration/round4/Transfer25.md), inserting the actual induced excess. In particular the marked link at any vertex of positive marked degree is triangle-free and nonbipartite. A bipartition signs its marked spokes alternately, giving the forbidden nonempty signing with both signs on every touched triangle. Positive marked degrees therefore start at five. Each inactive low has positive marked degree by the ambient minimum six and bare degree at most five. A high has marked degree at most seven.

By [Restore](../../round4/four_bare/Restore.md) a safe exterior eight costs at least 17 contacts. This uses the internal marked minimum eight, the inherited degree bounds and the bare count. The good comparison colouring on the 42 exterior vertices and $R(3,8)=28$ therefore force at least 15 exterior vertices with at least three contacts. Neither argument uses a marked degree bound on the exterior.

The [mixed price](../../round4/four_bare/Mixed.md) leaves $1698-450u-15\cdot78=528-450u$ after this reservation. At each exterior position having $i$ marked contacts into $A$, its additional charge is at least $\max(0,102i-168)$ by the union bound and ordinary prices. Here $K=97-u$ and $c=D-20-u$. No active degree deficit can increase the budget.

If all positive exterior marked degrees are at most seven, [Mixed](../../round4/four_bare/Mixed.md) applies directly. The only uses of this cap are the [peeling](../../../../inactive_recurrence/closure43/Peeling.md) and [tight cut](../../../../inactive_recurrence/closure43/Tight.md) bounds. At a sole positive vertex the 300 extra units from its odd link cycle use only that every other exterior vertex has no marked incidence. There must be a positive vertex since there is an inactive low. This case is impossible.

Suppose exactly one exterior vertex $y$ has marked degree at least eight. Let $S$ be the set of other exterior vertices of positive marked degree, $q=|S|$, and let $r,t$ be the numbers of marked neighbours of $y$ in $S,A$ respectively. Thus $8\le r+t\le13$. If $q=0$ then $102t-168>528$. Otherwise the marked cut $b$ of $S$ satisfies
$$
3q+2\le b\le7q,\qquad
102(b-r)-168q+\max(0,102t-168)\le528-450u.
$$
Indeed each of the $r$ edges to the same $y$ is counted in $b$ and removed once to give the marked active contacts of $S$. Integer enumeration forces $u=0$, $r=q$, $b=3q+2$ and gives precisely these possibilities under the displayed tests.

| $q$ | $t$ |
| --- | --- |
| 5 | 3 |
| 6 | 2 |
| 7 | 1, 2 |
| 8 | 0, 1, 2 |
| 9 | 0, 1 |

Every vertex of $S$ sees $y$, hence its induced graph is triangle-free and every edge within it is marked. Writing $h_x$ for the marked degree of $x\in S$, peeling gives $\sum_S (10-h_x)\le b$, so $\sum_S h_x\ge7q-2$. There are at least $2q-2$ edges within $S$, more than $q^2/4$ at $q=5,6$. Thus $t\le2$.

## Simultaneous signing

At $x\in S$ let $d_x$ count neighbours within $S$, and call the $h_x-d_x$ marked neighbours outside $S$ its outer positions. They consist of $y$ and active positions. In the triangle-free nonbipartite marked link of $x$, the degree of $y$ is at most $h_x-3$. Otherwise the neighbours of $y$ form one independent part and $y$ with at most one non-neighbour forms the other. All $d_x$ inner positions see $y$. Hence
$$
h_x-d_x\ge3,\qquad \sum_{x\in S}(h_x-d_x-3)=b-3q=2.
$$
Call a centre regular when it has just three outer positions. The exceptions are either two centres with four or one with five.

We sign every marked edge incident to $S$ and in one case one more edge. First choose signs at each centre on the spokes to its outer positions. Alternating signs on the outer link settle all triangles meeting $S$ only at that centre. For an edge $xz$ within $S$, every common neighbour is outer since $S$ is triangle-free. The sign on $xz$ is then available unless one common position gets two positive signs and another gets two negative signs. Call choices compatible when this obstruction is absent.

**Regular centres.** The outer positions are $y,p,p'$. In the link at $x$, $y$ has already attained the degree cap, so misses both active positions. These positions must be adjacent or the whole link would be bipartite with the inner positions on one side. Thus the four choices come from a free sign at $y$ and opposite signs at $p,p'$. Any inner neighbour shares $y$ and at most one of $p,p'$ by triangle-freeness of the link. Its fixed choices therefore forbid at most one of the four choices. At least two choices give equal signs to all positions shared with that neighbour and impose no restriction on it.

**Exceptions.** Sign these first. On four positions every triangle-free link is bipartite. If the two centres are adjacent, their common positions are independent by $K_4$-freeness. For at most two common positions choose opposite signs towards $y$ at the two centres. This leaves at most one possible constraint on their edge. With three or more common positions put the common positions in one part at the first centre, possible since at most one other position remains. This suffices for compatibility.

On five positions the only nonbipartite triangle-free link is a five-cycle. In this case let $a,b'$ be the two cycle neighbours of $y$. They account for all its marked neighbours in $A$ as $t\le2$. They are nonadjacent. Every other centre is regular and so cannot see both $y$ and $a$. Consequently the only triangle through $ya$ is $yax$, where $x$ is the exceptional centre. Alternate the five outer spokes along the path obtained by dropping the cycle edge $ya$. Sign $ya$ oppositely to the two like signs at the path ends. This handles every triangle touched by that extra edge.

**Completing a component.** Handle the connected components of the regular centres separately. When one contains a vertex with $d_x\le3$, root a spanning tree there and process vertices from leaves to root. Each vertex has at most three already processed neighbours, counting the exceptions, so a compatible choice exists.

Otherwise all its vertices have $d_x=4$. Within the component they have degree at least two. At most six edges go to the exceptions, each of which has $d_x\le3$. The component has at least four vertices whose deletion leaves it connected. Indeed, if there is no cut vertex, use triangle-freeness and minimum degree two. Otherwise choose a smallest component after deleting one cut vertex, minimising over all such deletions. It contains at least three vertices by the same degree and triangle conditions. None is a cut vertex of the original component since that would give a smaller separated piece. In a different piece there is also a non-cut vertex, for instance a vertex farthest in that piece from the deleted vertex.

Choose such a non-cut vertex $v$ with at most one edge to an exception, possible since $6<2\cdot4$. Choose an internal neighbour $w$ of $v$ in the component. Sign first at $v$ using one of the two or more choices imposing no restriction on $w$ and respecting the possible exceptional neighbour. Process the connected remainder by a tree rooted at $w$. Before the root, a parent is still unassigned. At the root, $v$ imposes no restriction. This gives compatible choices throughout.

Finally sign each inner edge independently by compatibility. All touched triangles have both signs. This contradicts reduction.

## Verification

From order67_unified_interval run

```sh
python3 -B hall/edge110/round5/one_inactive/Four.py
```

The script pins inputs at `96ac27ea986b23e75eeb0a1afb66978af37bc26c`, runs the earlier mixed arithmetic, reproduces the nine price pairs and checks the local sign tables, including 2,371 labelled pairs of four-position links and twelve odd five-position links. The global signing argument is mathematical. Imported restoration, price and peeling results retain their stated dependencies. There is no new Lean verification.
