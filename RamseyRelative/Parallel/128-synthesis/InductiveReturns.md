# Inductive returns from mandatory pairs and original triangles

**Result.** The smaller-cap comparison applies to a certificate chosen separately for each actual exterior selection. There is an exact edge-signing test for such a certificate. In a union of two safe shores, even arbitrarily many mandatory pairs supplied by one exterior tip admit a certificate. Failure requires two different tips on the crossing sides of one triangle and compulsory edges within a shore. The obstruction has a joint price in vertices and actual exterior points. A family based on an octahedron shows that a triangle-free mandatory graph does not suffice, even above the Ramsey threshold.

## 1. Unrestricted returns

Let $G$ be a $K_4$-free graph of cap $C$ at the first failure, so the comparison holds at every smaller cap. Use [the inherited order inputs](CrossingErasures.md#6-rigidity-at-partition-gap-one), $M(d)=R(3,d+1)-1$ and $M(0)=0$. Fix any original safe selection $R$ with $|R|=C-d>0$. In the [deletion test](ForestReturns.md#1-deletion-size-and-return-count-are-separate), $d=b-1$ and $R$ survives intrinsically outside the deleted region. Here we need only original safety. Choose any pool $W$ disjoint from $R$, and put
$$
 V=\{v\in W:R+v\text{ is safe in }G\}.
$$
One may include preliminary deletions in the pool. No requirement to choose one point per pair is imposed.

On $V$ mark as **mandatory** every original bare edge and every pair $uv$ with a common neighbour in $R$. Keep the list of all such neighbours. A set $J\subseteq V$ returns with $R$ exactly when it avoids the mandatory pairs and all original triangles inside $V$. This exhausts original conflicts by the number of their points in $J$. In particular a triangle inside $J$ cannot be ignored just because its edges have outside supports.

Seek a spanning subgraph $F\subseteq G[V]$ in which every mandatory pair is bare and every original triangle on $V$ survives or contains a bare edge of $F$. These conditions are necessary and sufficient for **every** intrinsically safe set of $F$ to return. Necessity follows by testing the forbidden pairs and triples themselves. The graph $F$ is $K_4$-free. If $|V|>M(d)$, smaller-cap comparison gives an intrinsically safe set of at least $d+1$ in $F$, contradicting the cap of $G$. This use of $F$ involves no common rewiring of different selections.

## 2. Exact signing and a structural obstruction

Edges in no triangle of $G[V]$ can all be retained. On the other edges use labels $-,0,+$, requiring every mandatory edge there to be negative. Require each original triangle to have all three labels zero or to contain **both signs**.

This is exact. From $F$ label erased edges positive, retained bare edges negative and retained supported edges zero. Conversely erase positives. Every negative edge becomes bare since every triangle through it contains a positive edge. A lost triangle contains a negative edge. This is the prescribed-sign version of [simultaneous ownership](SimultaneousOwnership.md#2-an-overlapping-repair-by-signed-weights).

Equivalently, failure means that some nonempty set of triangle constraints with the prescribed negative edges has no such signing. Choose an inclusion-minimal failing triangle family $\mathcal C$ with the pins fixed. Only its own incident edges are relevant. Let $E$ be their union and $P$ the pinned edges in $E$. Then $P\ne\varnothing$, and the family is connected through shared **unpinned** edges. Otherwise the zero signing works, or solutions on the separate parts combine. A single fully pinned triangle is allowed.

**Strict incidence condition.** Every nonempty set $J\subseteq E-P$ touches at least $|J|+1$ triangles of $\mathcal C$. In particular each unpinned edge occurs at least twice and
$$
                    |P|\ge |E|-|\mathcal C|+1.                    \tag{1}
$$

Suppose otherwise and take a smallest offending $J$. Its touched rows match to distinct columns of $J$. Indeed for $|J|>1$ deleting one column shows that exactly $|J|$ rows are touched, and all proper column subsets satisfy Hall. The singleton case is immediate. First sign the untouched rows by minimality, arbitrarily fixing any other labels outside $J$ consistently with the pins. Interpret fixed labels as $-1,0,1$. On the touched rows choose positive incidence coefficients with nonsingular square submatrix on $J$, for instance one on the matching and sufficiently small positive entries elsewhere on incidences. Solve for the real entries in $J$ making every touched weighted row sum zero. Their signs extend the signing because a positive weighted zero sum is all zero or uses both signs. This contradiction proves the condition. If there are no free edges, (1) still holds. Incidence counting alone is not claimed sufficient for failure.

## 3. Two safe shores force two different exterior tips

Suppose $G[W]$ splits into two triangle-free shores, as it does for a matching region contained in two original safe sets. Restrict the split to $V$. Every triangle has one internal edge and two crossing edges. Only pins on edges in triangles matter here, so they all have actual exterior tips.

* If no internal edge of a triangle is mandatory, sign every crossing edge negative and every internal edge positive on the triangle system.
* If no triangle has both crossing edges mandatory, sign every internal edge negative, every mandatory crossing edge negative and all other crossing edges positive.

Both rules split every triangle. Thus every failing core contains an internal pin and a triangle with two pinned crossing edges. Their tips in $R$ must be different, since a common tip would make a four-clique. This holds for **every** partition into two triangle-free shores. In particular a single exterior tip cannot obstruct certification in such a pool. The two tips are nonadjacent, since their shared corner is individually available. If not, returning it would create a triangle with them.

These rules apply to each triangle component separately. The obstruction involves the two types in the same component, not merely somewhere in the pool.

## 4. Price the full obstruction with frozen sources

For a fixed $R$ keep the following records. Return vertices and exterior points are separate kinds of objects.

* A blocked singleton records $w\in W$ and one original conflict showing $R+w$ unsafe. Its exterior part has size one or two.
* For each minimal signing obstruction on $V$ record the union of its triangle vertices and **one actual tip for each pinned edge**. Include all choices. Here take cores minimal in their triangle rows and also allow all subsets of available pins that already make them fail.

For a fixed candidate set $V$, deleting candidates $X$ and temporarily discarding $Y\subseteq R$ hits all its signing records exactly when the remaining triangle system on $V-X$ is signable with surviving pins. A residual failure has a minimal core with surviving sources. A recorded obstruction avoiding the deletion remains a failure. For this equivalence use all pin subsets, since removing one source can leave a smaller failing list.

For a price on the **whole pool**, generate the signing records on all of $W$ using all original triangle rows and all possible pins from $R$, even at initially blocked vertices. This is necessary because discarding a contact can revive a point. If $X\subseteq W$ and $Y\subseteq R$ hit both kinds of records in this enlarged list and $|Y|<|R|$, then
$$
       |X|+M(d+|Y|)-M(d)\ \ge\ |W|-M(d).                           \tag{2}
$$
Indeed every point left in $W-X$ is available for $R-Y$, and the remaining pins admit a certificate. Apply section 1 with deficit $d+|Y|$. With records only on $V$, the corresponding right side is $|V|-M(d)$ and one need not include singleton records. The price of dropping several exterior points is a single Ramsey difference, with no monotonicity assumption on the jumps. This is a charge for omitting points from a selection, not for physically deleting their witnesses.

In particular after discarding any $Y$ with $|Y|<|R|$, the signing cores on the original $V$ still require a return-vertex cover of size at least $[|V|-M(d+|Y|)]_+$. The same argument works with recomputed availability for $R-Y$.

## 5. A bounded contact test for a common deletion

In two shores, use either of the following simpler families on $V$ instead of signing cores.

1. The two ends of each pinned internal edge in a triangle, with its tip.
2. The three points of each triangle with both crossing edges pinned, with one tip per crossing edge.

Hitting either family suffices by section 3, so the same lower bound (2) applies to each separately, with the same convention for revivals. Write $s=|V|-M(d)>0$. Without dropping exterior points, the first family has a matching of at least $\lceil s/2\rceil$ disjoint pairs of return vertices and the second at least $\lceil s/3\rceil$ disjoint triples. Indeed endpoints of any maximal disjoint family cover it. Also at least $s$ different vertices must occur as the common corner of the two crossing edges, since deleting all such corners suffices. Tips may repeat across records. Deleting all but one of the exterior tip labels used by the crossing pins eliminates the second family. Thus if there are $j$ such labels, $|V|\le M(d+j-1)$.

Now fix a physical region $W$ with two triangle-free shores and $b=d+1<C$. Assume $g=|W|-M(d)>0$. A large exterior survivor of size $C-d$ must supply one of the following joint records.

* There are $g$ distinct blocked points and their singleton triggers.
* For some $0\le t<g$ there are $t$ distinct blocked points with their triggers, and on the remaining points at least $\lceil(g-t)/2\rceil$ disjoint internal pairs of type 1 and $\lceil(g-t)/3\rceil$ disjoint triangles of type 2, with actual tips. The two packings may intersect one another.

Take $t$ to be the actual number of blocked points in the second case. All triggers are selected together in the same $R$. Their union has size at most
$$
 \max\left(2g,\max_{1\le s\le g}\{2(g-s)+\lceil s/2\rceil+2\lceil s/3\rceil\}\right)=2g+1.
$$
This bounds the triggering points, not the extra witnesses supporting their mutual edges.

List these records with intrinsically safe trigger sets in $G-W$. Require the designated available points to be individually compatible with the triggers. Include every support by adding one exterior witness for each selected edge of the trigger set. A common deletion hitting all supports at cost at most $\Delta_b(C)-|W|$ pays: any survivor would still give one of the records, with its actual witnesses. One can greedily delete the trigger points of a surviving record and recompute exterior witnesses. When the initial budget is nonnegative, a first failure must permit at least $1+\lfloor(\Delta_b(C)-|W|)/(2g+1)\rfloor$ such successive records with disjoint trigger sets. This test does not require a matched region or implications. It gives no information at $g\le0$.

## 6. A triangle-free mandatory graph can already fail above threshold

Let $V=\{0,1,2,3,4,5\}$ induce the octahedron with nonedges $01,23,45$. Pin the cycle
$$
                         0,2,5,1,3,4,0.
$$
Each of the other six edges completes a triangle with two cycle edges. A certificate must erase all six to keep those pairs bare. But the two triangles $035$ and $124$ then have no edge left. In particular eliminating fully pinned triangles is insufficient.

Here $d=2$ and $|V|=6>M(2)=5$. A conditional return has size at most two: the only independent triples of the pinned cycle are the two alternating triples just displayed, both forbidden. Two opposite cycle points can return. This obstruction persists even when the artificial matched-pair restriction is dropped.

### Realization with an actual witness and arbitrary support multiplicity

Use the [icosahedral module at the mark $01$](ForestReturns.md#4-a-paid-family-with-no-tight-set-and-a-branch-requiring-both-losses) with $S_0=\{0,1,4,6,8,9,11\}$ and $T_0=\{2,4,6,7,9,11\}$. Use new names $v_i$ for the six octahedral points. Give each a private neighbour $l_i$ and add $z_i$ adjacent to $l_i$. Write $(c_i,t_i)=(v_i,l_i)$ for $i<4$ and $(l_i,v_i)$ otherwise. Append paths $7-a_i-d_i-c_i$. Give each pinned cycle edge $k\ge1$ new tips adjacent to its ends. Let $P$ consist of these $6k$ tips and the six $z_i$. Add an independent set $H$ of size $6k+2$ with all edges to $P$. No further edges are added.

The graph is $K_4$-free. The appended path edges, the $v_i l_i,l_i z_i$ and the complete join edges are bare. Extend $S_0$ by $H$ and all $a_i,c_i$, and $T_0$ by $H$ and all $d_i,t_i$. They retain the erasure and intrinsic opening properties. In particular $v_0,\ldots,v_3$ induce a triangle-free graph and their edges retain supports. The rank is
$$
                         C=6+12+|H|=20+6k.
$$
Without points of $P$ the bare pairs give this upper bound, attained by the displayed top. With any point of $P$, all of $H$ is excluded. Each selected leaf costs its own $z_i$. Each cycle edge induced by the selected octahedral set $J$ excludes at least one distinct tip. Deleting one point per such edge leaves a triangle-free selection avoiding all pinned pairs, of size at most two. Thus $|J|$ minus the number of these edges is at most two, giving the same upper bound since $|P|+2=6+|H|$. An eligible intrinsic top must use the old top $T_0$, forcing the $d_i$ and excluding the $c_i$. Hence it cannot improve the displayed overlap even if it omits $H$.

Match the two bare pairs $a_i,d_i$ and $c_i,t_i$ per index. Take $W$ to consist of the six latter pairs. The selection
$$
                   R=(S_0-\{0\})\cup\{a_i:0\le i<6\}\cup P
$$
survives intrinsically outside $W$ with size $C-2$. The six leaves are blocked and precisely the octahedron remains available with the prescribed cycle pins. The region cost $12$ fits $\Delta_3(C)$ by the [four-point step](../111-synthesis/Bridge.md#2-global-constructions-and-reusable-outputs). Erasing a tip label from the selection cannot remove its mandatory edge until all $k$ sources for that edge are gone.

**Why this is not a first failure.** Delete $P\cup H$ instead. Its cost is $2|H|+4$, while its rank drop is at least $|H|$, paid by the same four-point step. Thus local failure of the certificate and a large exterior survivor at the tested price can coexist with a separate paid region.

## 7. Scope and checks

The remaining obstruction is a simultaneous supply of singleton blockers and overlapping pinned triangle systems at the required prices. The signing criterion is exact for making every safe selection of the certificate graph a valid return. Failure of that representation does not generally rule out a large individual return. No universal contradiction is proved.

Run [inductive_returns.py](inductive_returns.py) with assertions enabled. It compares subgraphs with signings on 22,228 pin sets in all 958 labelled five-point $K_4$-free graphs, including 5,910 failures, and checks both two-shore necessities. It also verifies the octahedral failure by both tests and checks the witness construction at multiplicities 1, 2 and 4. The symbolic arguments remain paper proofs.
