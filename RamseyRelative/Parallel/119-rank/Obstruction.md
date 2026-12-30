# Both supported paths can coexist with zero legal cross pairs

This answers the **local** forcing question negatively. It identifies a missing global step for [Conversion](Conversion.md). The family below has the mixed rows, both supported paths, the exact cap, $d=e=0$, and a violation for **every** guard and every allowed cross-edge edit. It even tolerates repeated link thinning. There is no common trace across the guards.

These are local hosts, **not first failures**. The equations $n=M(C)+1$ and global mark minimality are not used or satisfied. Thus the implication *at a first failure* remains open. A proof there must use more than the paths, the rank restrictions arising from the cap, and the local hypotheses tested here.

## 1. Parameters and claim

Use integers $m\ge10$ and $t\ge0$. There are finite simple $K_4$-free hosts with
$$
 n=213+3m+5t,\quad S(G)=C=125+2m+2t,\quad
 r=72+2t,\quad g=g_*=2m+49,\quad |X|=\beta(X)=36.
$$
In particular $r+g=C-4$. The two length-three paths share both tips and both middle-edge witnesses. Every $W_0,U$ pair has a common neighbour through two **bare** edges in $D$, so the entire set of legal additions in Conversion §2 is empty, before or after thinning. The same holds for $W_0,p$ and $H,B$. Every violation exhibited below uses only the four sites $0,3,6,12$ and an intrinsic exterior selection of size $C-3$.

For orientation, $n\le5\lfloor C/2\rfloor\le M(C)$ by disjoint pentagons. In fact this order admits a zero-mark host at the cap by restriction. The examples deliberately separate the local inference from the global comparison.

## 2. Construction

All lists below specify undirected edges. Unspecified pairs are nonedges. Number parts and entries starting at zero. The executable definition is [obstruction.py](obstruction.py).

Start with the cycle $x,u,y,v,w,l$, the hub $a$ on its six vertices, four labels $Y$ seeing $y,v,w$, four labels $L$ seeing $v,w,l$, and $p$ seeing $u,v,w$. Make independent $A,B$ of size $m$ seeing $u,y$ and $x,l$ respectively. Take four independent $Q_i$ seeing $u,x$, of which all except $Q_0$ also see $y,l$. Join $Q_0$ to $A_0,B_0$. Add $s_u,s_x$ seeing their indicated root and $Q_0,Q_1$. Start $X$ with these two and three new labels $Z_0,Z_1,Z_2$.

### The part $W_0$

For each of the nine labels in $\{a\}\cup Y\cup L$ build one separate block. Its owner sees an eight-cycle with rim vertices indexed $0,\ldots,7$. Add the four opposite edges $i,i+4$, $0\le i<4$, and complete each to a triangle with its own new vertex. These twelve vertices form the block. Colour the rim in order
$$
 2,1,0,2,1,0,1,0
$$
and give the new vertices the missing colour on their triangle. This is proper. Call the union of the nine blocks the core. Take also $t$ disjoint five-cycles coloured $0,1,0,1,2$. Together with the core they form $W_0$. Each point of colour $i$ sees $A_i,Q_{i+1},Z_i$. All three spokes are bare. In particular no point of $W_0$ can go in guard 6 or guard 12.

### Keeping the witnesses under thinning

Use the following graph on positions $0,\ldots,11$. For $i$ modulo five join 10 to $i$, 11 to $5+i$, put cycles on the lower and upper five positions, and join $i$ to $5+i$ and $5+((i+1)\bmod5)$. This is the icosahedral graph. Replace positions 10 and 0 by two specified independent sets. Retain **exactly** their existing cross edges. For the other ten positions use fresh singletons and put in all indicated joins. Each old cross edge is now in a copy of the icosahedron. In particular at either endpoint of every edge of the copy, the other endpoint lies on a five-cycle in its link.

Do this for each unordered pair of distinct core colour classes (smaller colour at 10). Do it once more with $\{Q_0\}$ at 10 and $\{s_u,s_x\}$ at 0. The following rows describe the positions in numerical order. A dash denotes an already specified position. Entries 6, 0, 12 add the new vertex to $X$ and indicate its guard. An entry $h$ adds a new vertex to $H_0$.

| use | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| core pair | – | 6 | 0 | 6 | 0 | 6 | 12 | $h$ | 12 | $h$ | – | 0 |
| path pair | – | 0 | 6 | 0 | $h$ | 0 | $h$ | 12 | $h$ | 12 | – | 6 |

The original five points of $X$ all use 6. The table gives $5+3\cdot8+7=36$ vertices of $X$ and nine special points of $H_0$. The indicated guard classes are independent, the first misses $N(A)$, and the last misses $N(Q)$. These facts can also be checked from the two cycles and the two joins per index above.

### Finishing the graph

For each point of $A\cup Q\cup X$ give $H_0$ one further, distinct point and join the pair. Join every member of $H_0$ to $v,w$. Finally join each $Z_i$ to all of $B,H_0,\{p\}$, counting any repeated prescription only once. In particular
$$
 |H_0|=m+49,\qquad U=B\cup H_0.
$$
The prescribed matching of $A\cup Q\cup X$ into $H_0$ is bare. For a non-$Z$ point its new partner has just that point, $v,w$ and the three $Z_i$ as neighbours, and none of these other neighbours sees the point. At a $Z_i$ even the joins to *all* of $U,p$ are bare because its neighbourhood consists of an independent colour class in $W_0$ and the independent $U\cup\{p\}$, anticomplete to that class.

The construction is $K_4$-free. A finite check for the base $m=10,t=0$ is included below. For every edge the checker tests independence of its entire common neighbourhood. Increasing $m$ adds a new $A$ point with its matched partner and an ordinary $B$ point. The only triangle on that new $A$ point uses $uy$, the new partner has only the triangle through $vw$, and the new $B$ point has only the triangle through $xl$. At added pentagons all incident edges are bare by proper colouring and the three independent external neighbours per vertex. Thus the base check suffices for all parameters.

## 3. Rows and paths

The three minimum rows are
$$
 \{x,u,a,y,l,p\}\cup Q,\qquad
 \{y,v,a,u,w\}\cup Y,\qquad
 \{w,l,a,v,x\}\cup L.
$$
At each pair remove the mates and common tips. Each remaining root link is covered by the indicated crossing partner, and at $u$ the bare spoke to $p$ must be paid separately. Each crossing partner has a nonempty star there, from the corresponding crossing tips, so the prices are $10,9,9$. In particular at $y,l$ there is no extra edge to cover involving $Q_0$, since it misses both, and at $u,x$ all four $Q$ points have already been removed. No other root spoke is bare. The union has size 20 and the last two leave the exterior $D$ of order $n-15$.

Here $T=Q$, $J=\varnothing$, $H=H_0\cup\{p\}$, and the minimal classes of Bare §2 are exactly $A,B$. The six roots induce just the cycle. The two paid returns and the return of $ux$ on $R$ follow from the rows. The three crossings on $R$ have tips $A,H_0,B$. All $X$ points see $U$ by their assigned partners, and $W_0$ misses $U$. Thus the constructed partition is precisely the rank partition.

The paths are
$$
 A_0,Q_0,s_u,Q_1 \qquad\text{and}\qquad B_0,Q_0,s_x,Q_1 .
$$
Their even edges have the same two witnesses, positions 1 and 4 of the path copy, in $D$. The first and last edges are bare in $D$. In particular the paths need no different choices of support graph.

## 4. Exact cap and ranks

In each block at most eight points can be taken, two per designated triangle. If its owner is selected, the selected rim points must be independent. Four independent points on the eight-cycle would alternate and hence contain an opposite pair. So at most three rim points and four other block points remain. The block **including its owner** contributes at most eight. Each additional pentagon contributes at most two by its bare edges. This accounts for $W_0$ and all nine owners at a combined cost of $72+2t$.

The bare matching bounds the contribution of $H_0\cup A\cup Q\cup X$ by $|H_0|$. Add at most $|B|$ for $B$. When $B,H_0$ are both hit, the pairs $xl,vw$ cannot be taken in full, and $u,p$ cannot be taken together. This gives at most four among the six roots and $p$. If $B$ is missed its deficit covers even all seven. If $B$ is hit but $H_0$ missed, the nine unmatched special $H_0$ labels already give more than the three needed units of slack. Thus the cap is at most $C$.

Conversely take any two points of each designated triangle and any independent pair of each pentagon. This selection $P$ is intrinsically safe in $D$. The only triangles internal to the core are the designated ones (the rim with its opposite edges is triangle-free), and all core edges are marked in $D$. Take all of $U,p$ and $y,l,v$ as well. The first group $U,p$ is independent and anticomplete to $W_0$, and the three-root return applies. This attains $C$. The same bounds on the individual domains give $r=72+2t$ and $g=|U|$. Each $Z_i$ witnesses all required $B,H$ pairs so $g_*=g$.

## 5. Why every Conversion edit fails

Consider any admissible guard in $W$, even one not covering $X$. Only $S_0$ can meet $W_0$, since all its vertices have bare contacts with both $A$ and $Q$. It meets each designated triangle at most once. On each pentagon it removes at most two vertices, leaving at least three and hence an independent pair. Choose $P$ from §4 **after** seeing this guard, avoiding it. Every individual point of $W_0$ can be guarded by a singleton at 0, so there is no universal $P$ over all guards.

The same reasoning works after any sequence of the bipartite-component spoke deletions of [119 §1](README.md) in the exterior. Indeed, consider the first deletion of an edge in any of the specified icosahedral copies. At the deleting centre the other endpoint still lies on a five-cycle of the link, impossible in a bipartite component. All core edges therefore retain their marks in the edited exterior, and the supported middle edges retain their witnesses. Originally bare edges cannot be erased this way. In particular the guard restrictions and the pentagon calculation persist.

For each $s\in W_0$ of colour $i$ and each $z\in U\cup\{p\}$, the two edges $sZ_i,Z_i z$ stay bare. Thus **no** $sz$ can be added under Conversion §2 or Tight §2. Likewise no $H,B$ completion edge can be added. In the notation of Conversion the surviving $U$ maximum is all of $U$, there are no forbidden singletons or pairs from the cross additions, and $\sigma=r$ for every full guard and extension. This conclusion does not interchange the order of the quantifiers.

In the fifteen-site output the intrinsic selection $P\cup U\cup\{p\}$ accepts $0,3,6,12$. The four sites are independent. Their rows meet only the guards and $A,Q$, all missed. This gives exactly $C+1$ selected points. The failure persists even for permitted enlargements of the two old classes. Only $s_u,s_x$ can be added, both outside the displayed selection. Completion or cross additions involving a newly classified $s_x$ cannot erase the bare two-step witnesses to the original $U,p$ or forbid a selected pair.

Consequently the local hypotheses do not force the requested disjunction. The rigid part of the obstruction is the common-neighbour test for the **legality** of a cross edge, even though none of the $Z_i$ needs to occur in the violating trace. A different edit that changes those bare spokes, or a global reason this geometry cannot occur at the first failing order, is outside this exclusion.

## 6. Verification

This is a construction and paper proof with a deterministic finite base check. No Lean theorem or search-based nonexistence claim is used. Run from this directory with Python 3.10 or later. The script imports the pinned [guard.py](../../JointRepair/guard.py) helpers. The arguments are $m,t$. The second run also tests the pentagon extension.

~~~text
python -B obstruction.py
order 243 prices 10 9 9
W0 108 X = beta 36 r 72 g = g_star 69 cap 145
protected edges 182 legal cross pairs 0 witness size 146
marks 1430 to 1142

python -B obstruction.py 12 60
order 549 prices 10 9 9
W0 408 X = beta 36 r 192 g = g_star 73 cap 269
protected edges 182 legal cross pairs 0 witness size 270
marks 1442 to 1142
~~~

The checks include all common-neighbour tests for clique exclusion, row minimality by trying smaller covers, the two path witnesses, the independent guard partition, bare matching, every core edge and both middle edges in copies with five-cycle links, and all $W_0,U$ pairs. In a copy each link is checked to be 2-regular on five vertices, forcing a five-cycle. The script checks an attaining input set and a violating output set with marks recomputed, for the displayed full guard. The upper bounds and the quantifier over all guards and thinnings are proved in §§4–5. The printed cap comes from the proved formula.
