# Three simultaneous vetoes on a marked edge

**Result.** Work in any minimum-marked first failure. If $i$ has a three-colourable link, **no marked edge has both ends at distance at least four from $i$**. If a marked vertex $v$ is that far away, then its distance is exactly four. Each marked neighbour $u$ of $v$ has length-three paths from $i$ starting in all three colours of every proper three-colouring of the marked link of $i$. There is a single link component at $i$ on which this holds for a given $u$.

There is also a short-distance result. For any unmarked $i$ nonadjacent to both ends of a marked edge $uv$, length-three paths from $i$ to $u$ and $v$ can be chosen with the **same first step**, even after erasing $uv$. Section 4 gives distinct first steps simultaneously for a pool.

More generally, if an independent pool has no incident bare edge and is at distance at least four from both endpoints of a marked edge, deleting vertices to make its neighbourhood three-colourable costs at least the size of the pool. Section 5 gives the stronger version with bare contacts.

These are symbolic paper proofs. They use strict mark descent without the squared-degree tie-break of [the two-copy result](BipartiteVeto.md).

## 1. Three choices in one graph

Use [one first failure](StructuralGuide.md) of order $M(C)+1$ and safe rank $C$. Write $H=G-uv$ for the graph with just the marked edge $uv$ erased, and $Z=N_G(u)\cap N_G(v)$. This nonempty set is independent by four-clique exclusion. Use the three sets
$$
                       A_1=\{u\},\quad A_2=\{v\},\quad A_3=Z.
$$
Outside their union take any three disjoint sets $R_1,R_2,R_3$, each independent in $H$. Between $R_j$ and $A_j$ add every missing edge whose endpoints have no common neighbour in **$H$**, testing all distances before any addition.

There is no triangle using a new edge. One added edge alone is excluded by the test. Two incident additions would need an edge inside one of the independent sets, since the six sets are disjoint. The output therefore remains four-clique-free and has strictly fewer marks than $G$. There is a safe $(C+1)$-set $W$ in it. It was safe in $H$ since all bare edges there stayed bare. Its only possible original conflicts are triangles through $uv$, and at least one must occur. Consequently
$$
         u,v\in W,\quad Z\cap W\ne\varnothing,\quad
         N_H(x)\cap N_H(a)\ne\varnothing
             \quad(x\in W\cap R_j,\ a\in W\cap A_j).                 \tag{1}
$$
Indeed otherwise $xa$ was bare or became bare by addition. If $xa$ was present then a supporting tip in $H$ must lie outside $W$. A common neighbour certifying a missing edge need not be outside $W$.

In particular a point on a list is excluded if it is remote from every member of the corresponding set, meaning distance at least three in $H$. More strongly, on the third list it must reach **every selected tip** in two steps to survive. The two original maxima $W-u$ and $W-v$ are available for this one choice of all lists. No common witness for different list assignments is assumed.

## 2. Forcing all colours at the boundary

Fix a vertex $i$ with a three-colourable link. Write $B_i$ for its bare neighbours and $L_i$ for the subgraph induced by its marked neighbours. Bare neighbours are isolates in the full neighbourhood. Suppose $d_G(i,v)\ge4$ and $uv$ is marked. Then $u$ and every point of $Z$ have distance at least three from $i$. In particular the closed neighbourhood of $i$ misses all three sets $A_j$.

For **any ordered proper colouring** of $L_i$ with independent classes $P,Q,S$, allowing empty classes, take
$$
                      R_1=P,\qquad R_2=Q\cup B_i,\qquad R_3=\{i\}.
$$
Equation (1) excludes $i$ and all of $Q\cup B_i$. Now $W-v$ is an original maximum. It must block $i$ by a link edge since it misses $B_i$. The only possibility is an edge $xy$ with $x\in P$, $y\in S$. From (1) there is a path
$$
                         i,x,t,u\quad\text{in }H.                    \tag{2}
$$
The vertices are distinct since $d_G(i,u)\ge3$. The same $W$ contains $x,y,u,v$ and a tip in $Z$. The contact $xy$ is genuinely selected, although its tip in $H$ may just be $i$.

This proves the distance and colour assertions by permuting colours. In fact put
$$
             D_u=\{x\in V(L_i):N_H(x)\cap N_H(u)\ne\varnothing\}.
$$
If in each component some proper three-colouring uses at most two colours on $D_u$ there, permute the colours separately to miss $P$ throughout. This contradicts (2). Thus at least one component needs all three colours on $D_u$ in every proper three-colouring. In particular there are three distinct first steps. The paths may share later vertices. A bipartite link rules out the far marked vertex altogether.

**Layer consequence.** The region at distance at least four from $i$ induces a triangle-free graph, all of whose internal edges are bare in $G$. Its marked vertices are in layer four and all their marked neighbours lie in layer three. When $i$ itself is marked, every unmarked vertex has distance at most three from it by [the exact length-three theorem](BipartiteVeto.md#common-neighbours-and-paths-of-length-exactly-three), so no vertex is farther than four. This does not exclude bare edges within layer four.

## 3. A shared first step at short distance

Let $i$ be unmarked and nonadjacent to $u,v$. Then $U=N_G(i)$ is independent. Put $R_3=\{i\}$. For each $x\in U-Z$ put it on the first list if it has no common neighbour with $u$ in $H$, and on the second otherwise. Write
$$
       D=\{x\in U: N_H(x)\cap N_H(u)\ne\varnothing,\
                     N_H(x)\cap N_H(v)\ne\varnothing\}.
$$
We claim $D\ne\varnothing$.

* If $i\in W$, take $z\in W\cap Z$. There is a common neighbour $x$ of $i,z$ in $H$ by (1). Then $x\in D$ via $z$ for both ends. Also $x\notin W$ by bareness of $ix$.
* Otherwise the maximum $W-v$ must meet $U$, since $i$ is unmarked. Take $x$ in this intersection. If $x\notin Z$, (1) and the list assignment put it in $D$. If $x\in Z$, both $ux$ and $vx$ need supporting tips in $H$ outside $W$, again giving $x\in D$.

The two resulting walks of length three are paths since $i$ is nonadjacent to the ends. Neither can traverse the erased edge. In the second case $x$ lies in both original maxima.

## 4. Capacity at a common witness

Let $P$ be any independent set anticomplete to $\{u,v\}$ and disjoint from it, with $U=N_G(P)$ independent. In particular all members of $P$ are unmarked, so $P$ misses $Z$. Use the lists of section 3 with $R_3=P$ and this $U$. Define $D$ as there. Fix a single resulting $W$. For every $z\in Z\cap W$ put
$$
          D_z=D\cap N_H(z),\qquad m(x)=|N_G(x)\cap P|.
$$
The following assignments coexist.

1. Match $P-W$ into $D\cap W$ along original edges. Indeed every subset $B$ of these missing labels has at least $|B|$ neighbours in $W-v$, since deleting those neighbours and inserting $B$ preserves original safety. They are all in $D$ by the same argument as above. Apply Hall.
2. For every $i\in P\cap W$ choose a common neighbour of $i,z$ supplied by (1). It belongs to $D_z-W$ and can be used at most $m(x)$ times. These choices may change with $z$, while the first matching is fixed.

Thus for any $B\subseteq P$, writing $U_B=N_G(B)$ and $m_B(x)=|N_G(x)\cap B|$, we have
$$
 \boxed{|B|\le |D\cap W\cap U_B|+
            \sum_{x\in D_z-W}m_B(x)
        \le |D\cap U_B|+\sum_{x\in D_z\cap U_B}(m_B(x)-1).}          \tag{3}
$$
In particular pairwise disjoint neighbourhoods give distinct first steps for **all** labels into $D$ in one assignment. For arbitrary multiplicities, if no point of $U$ touches $Z$, all labels must be outside $W$ and the first matching suffices. Charging a repeated contact on the selected side would miss this distinction.

## 5. What survives for arbitrary links

If both endpoints have distance at least four from $i$, no colouring hypothesis is needed to force the following simultaneous obstruction. For every two disjoint independent sets $P,Q$ in $L_i$, use exactly the lists from section 2. Both $P$ and $Q$ are now excluded. Some edge of $L_i-(P\cup Q)$ must occur in an actual witness $W$ avoiding $i,B_i,P,Q$. In particular even the subfamily of edges selectable on such witnesses with just $i,B_i$ forbidden has no vertex cover inducing a bipartite subgraph of $L_i$. This need not follow from high chromatic number of the full link alone.

### A simultaneous deletion theorem

Take any independent pool $I$ at distance at least four from both ends. Write $U=N_G(I)$. On $U$ put three colours with the following rules.

* Red and blue each form an independent set in $G$.
* White cannot be used at any bare neighbour of a label. On any edge with a tip in $I$, at most one end is white.

For any deletion $X\subseteq U$ that permits such a colouring on $U-X$, with all conditions frozen in $G$,
$$
                              |X|\ge |I|.                            \tag{4}
$$
Indeed put red and blue on the two endpoint lists and put $I$ on the tip list. All three classes so listed must be absent from the resulting $W$ by distance. Let $T=W-v$. The set $(T-X)\cup I$ is safe in $G$. Every neighbour of $I$ remaining in $T-X$ is white, so neither a bare edge nor a triangle involving one label can occur. Thus even $|T\cap X|\ge |I|$.

More precisely for every $A\subseteq I$ the same argument deleting just $T\cap X\cap N_G(A)$ gives
$$
                         |T\cap X\cap N_G(A)|\ge |A|.
$$
By Hall there is one matching of the whole pool to distinct deleted points **present in the same maximum**. The matching can even use only incidences inside actual blockers. For label $i$ retain $ix$ only if $x\in X\cap T$ belongs to a bare neighbour singleton or a link edge contained in $T$ at $i$. Every such blocker meets $X$ by the rules, so deleting these retained neighbours again suffices for each $A$. The endpoint $u$ is outside $U$, and hence both $W-u$ and $W-v$ give the very same blockers on $U$.

When there are no bare contacts, ordinary three-colouring after deletion suffices. Thus the minimum number of deletions for ordinary three-colouring is at least $|I|$. With bare contacts a convenient sufficient condition is that every such neighbour receiving a colour takes red or blue. For any fixed red and blue classes the witness is chosen before the remaining white class, so the argument works simultaneously for every permissible choice of white points in the remaining neighbourhood.

A local obstruction to the colouring step is already supplied by a cone over any triangle-free graph of chromatic number at least four. No two independent sets in its link hit all link edges, since their complement would give a third independent class. Such a cone by itself is never a first failure. Deleting its apex retains the whole base as an originally safe set. This example addresses only the link colouring and does not supply the required simultaneous witnesses.

[Checks](three_vetoes.py) exercise the simultaneous additions, colour witnesses and contact assignments on local examples. The outstanding issue is to force a suitable obstruction for arbitrary links and distances. The construction uses minimum markedness throughout and makes no new numerical cap claim.
