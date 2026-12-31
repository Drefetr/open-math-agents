# Two copies and a bipartite veto

**Result.** Among minimum-marked first failures of order $M(C)+1$, choose one maximizing the sum of squared marked degrees. In this graph any two nonadjacent marked vertices with three-colourable links have a path of length **exactly three**. The same holds between any unmarked vertex and any nonadjacent marked vertex, regardless of link chromatic number. This includes pairs with common neighbours. More generally a pair at distance at least four has to pay a link decomposition inequality in both directions.

At a suitable maximum-marked-degree vertex $v$, every other vertex $i$ belongs to a maximum of $G-v$ avoiding **any prescribed bipartite subset** of $N_G(v)$ at distance at least three from $i$ in $G-v$. The same maximum must contain an actual blocker for $v$. There is also a simultaneous version at every smaller cap with an arbitrary common bipartite veto and omissions. The graph on the veto set can have arbitrarily many edges.

## 1. The two copies

Use [the first-failure hypotheses](StructuralGuide.md), $M(c)=R(3,c+1)-1$. Write $g(u)$ for the number of marked edges incident to $u$ in $G$, $P_u$ for their other ends and $B_u$ for the bare neighbours. The link $L_u=G[P_u]$ is triangle-free by four-clique exclusion. The bare neighbours are isolates in the full neighbourhood.

Take a marked vertex $v$, set $H=G-v$, and take $i\in V(H)$. Call a set remote if all its vertices have distance at least three from $i$ in $H$, allowing infinity. Take a remote bipartite set $R$ with independent shores $R_0,R_1$. Add to $H$ a copy $i'$ joined to $N_H(i)$, with no edge to $i$. Join $i$ also to $R_0$ and $i'$ also to $R_1$.

The latter edges are bare because each shore is independent and anticomplete to $N_H(i)$. Edges between shores cause no triangle. The graph is four-clique-free. Old edges gaining a tip already had tip $i$ in $H$. Thus its mark count is exactly
$$
                          m(H)+g_H(i),                              \tag{1}
$$
where $m$ counts marked edges and $g_H$ is intrinsic. A safe selection projects to a safe set in $H$ by identifying the two copies, losing at most one point. An excess over $C$ therefore yields an intrinsic $C$-set in $H$ through $i$ avoiding $R$, since both copies occur. Conversely every such set lifts to an excess by using both copies.

More precisely, for $T$ safe in $H$ put $q(T)=|\{j\in\{0,1\}:T\cap R_j=\varnothing\}|$. The new rank is
$$
             \max_T \left(|T|+\mathbf 1_{i\in T}(q(T)-1)\right).
$$
A choice containing $i$ can use exactly the copies corresponding to the missed shores, possibly neither. Conversely project any output selection, counting one or two copies as one occurrence of $i$. The rank can fall if every maximum contains $i$ and meets both shores. For example take just three isolates $i,a,b$ in $H$ with $R_0=\{a\}$ and $R_1=\{b\}$. The old rank is three and the new graph is two disjoint edges.

This makes two independent vetoes simultaneous. Applying the [one-copy test](CrossSites.md#at-a-maximum-marked-degree-there-is-no-exceptional-label) separately to the shores would allow different maxima.

## 2. Choosing the deletion once

Among minimum-marked first failures maximize
$$
                  \Phi(G)=\sum_x g(x)^2,\qquad
                  w(u)=\sum_{x\in P_u}g(x).
$$
Here $w$ is just notation, not a second objective. We can additionally minimize the number of bare edges after maximizing $\Phi$, so every bare edge is essential. Removing it would preserve all triangles and marked degrees. The first-failure hypothesis supplies a marked vertex, since a triangle-free graph of this order has an independent $(C+1)$-set. Choose $v$ maximizing $g$, breaking ties by **minimizing** $w$.

For any $i\ne v$, (1) strictly improves marks unless
$$
 g_H(i)=g(i)=g(v),\qquad m(G)-m(H)=g(v).
$$
In that equality case no surviving edge lost its last tip and $i$ is not marked-adjacent to $v$. The marked degrees at the two replaced positions have the same squares as before. Every other degree changes by the difference of the membership indicators for $P_i$ and $P_v$. Consequently
$$
                 \Phi(G')-\Phi(G)
                    =2(w(i)-w(v))+|P_i\triangle P_v|.               \tag{2}
$$
Thus if $P_i\ne P_v$ we get an excess for **every** remote bipartite set. This argument also applies to any marked deletion $v$ and any $i$ with $g(i)<g(v)$, or with equal degrees, distinct marked neighbourhoods and $w(i)\ge w(v)$.

When $P_i=P_v$ the part of $N_G(v)$ remote from $i$ is contained in $B_v$, hence independent. For clarity, take just this independent veto on the copy. Omit one marked neighbour of $i$ in $H$ from the copy row if there is one. All bare neighbours remain and the added marks number strictly less than $g(v)$. An excess uses the copy with an intrinsic $C$-set avoiding the veto. If the set misses $i$, discard the omitted neighbour if present and insert $i$. All possible link edges avoiding that neighbour were forbidden by the copy, so the resulting set is safe and has size $C$ by the cap. This is the one-point exchange. It proves the stated conclusion for $R\subseteq N_G(v)$ in the tie as well. We make no general bipartite-veto assertion outside that neighbourhood in the identical case.

## 3. Testing the actual blockers at this same vertex

Fix the $v$ selected in section 2. For every $i\ne v$ let $D$ be the remote part of $N_G(v)$ in $H$. Form a list of sets $E$ in $H$ by taking each original bare edge or triangle through $v$, removing $v$ and then removing $i$ if present. Keep only records for which $\{i\}\cup E$ is contained in an intrinsic $C$-set of $H$. If a record is empty then $iv$ was bare and the test at this $i$ is automatic.

For every bipartite $R\subseteq D$ there is **one intrinsic $C$-set** through $i$, avoiding $R$ and containing some whole record. Indeed section 2 gives the set, which was safe in $G$ and cannot take $v$. In particular every two-point record used has a surviving tip in $H$ outside that set. The test can be weakened by retaining all records for which $\{i\}\cup E$ is intrinsically safe.

Thus no bipartite subset of $D$ hits every record. Equivalently the following partial colouring is impossible. Give each point of $D$ one of red, blue or blank. Forbid monochromatic red and blue edges of $H[D]$ and require a nonblank point in every record. Records meeting $D$ just once force that point nonblank. This obstruction follows from simultaneous avoidance even though individual records might have been obtained from different maxima.

In particular if $i$ has distance at least four from $v$ in $G$, all of $N_G(v)$ is remote. The bare neighbours can all be vetoed. For **each** bipartite induced subset of $L_v$ some maximum through $i$ avoiding it and all bare neighbours selects a link edge outside that subset with an actual surviving tip. Three-colourability would contradict this by vetoing two colours. Even a bipartite cover of the link edges occurring in those maxima suffices.

## 4. Paying for a nonbipartite remainder

The following quantitative version works for any minimum-marked first failure, without the tie-break. For a triangle-free graph $L$ set
$$
 c(L)=\min_{S\ \mathrm{independent\ in}\ L}
     \sum_{K\ \mathrm{nonbipartite\ component\ of}\ L-S}|K|.
$$
Then $c(L)=0$ precisely for three-colourable $L$, and $c(L)\le |L|-\alpha(L)$.

For any marked $v$ and any $i$ at distance at least four in $G$,
$$
                  \boxed{g(i)\ \ge\ g(v)-c(L_v)
                                    \ \ge\ \alpha(L_v).}           \tag{3}
$$
To prove this take a minimizing $S$. Use the two copies from section 1 with the following modified rows. Give the old $i$ extra neighbours $S\cup B_v$. Give $i'$ the whole of every nonbipartite component of $L_v-S$ and one shore of each bipartite component. The extras are anticomplete to $N_G(i)$ by distance. The first is independent and the second is triangle-free. All old edges receiving new tips were marked in **$G$** since they had tip $v$ or $i$. This time we need not preserve the intrinsic status in $H$.

Identify the copies in a safe selection. It projects to a safe set in $G-v$ with status frozen in $G$. If both copies were selected the projected set avoids $B_v$ and $S$. Every surviving link edge either has an endpoint forbidden by a bare shore contact or forms a triangle with the second copy. Thus the set takes back $v$, preserving size. The output has cap at most $C$. Its marks number at most
$$
                    m(G)-g(v)+g(i)+c(L_v).
$$
The old $i$ retains its marks, the duplicate pays $g(i)$ for the original link, and only the nonbipartite components add marked contacts. Edges given back a lost tip were already budgeted in $m(G)$. This proves (3).

If both marked links are three-colourable, applying (3) in both directions forces equal degrees. Orient the pair with $w(i)\ge w(v)$ in the graph maximizing $\Phi$. The marked neighbourhoods are disjoint and nonempty. Section 2 now gives the same remote veto contradiction as in section 3. If $i$ is unmarked, (3) itself is impossible. Thus the two distance conclusions hold simultaneously.
### Common neighbours and paths of length exactly three

Suppose $i,v$ are nonadjacent and there is no path of length three between them. Every common neighbour is bare-adjacent to both. Indeed a triangle on either contact would give such a path through its third point. These common neighbours are automatically excluded when either copy of $i$ is selected. All remaining neighbours of $v$ are remote from $i$. Therefore simply omit the common neighbours from the extra contacts $B_v$ in the paid construction. Inequality (3) still holds. In the three-colourable tie apply the bipartite veto to $B_v-N_G(i)$ and two colours of $L_v$. A maximum through $i$ already avoids the omitted common neighbours. The same contradiction proves both length-three assertions.

**A stronger alternative for an unmarked endpoint.** In any minimum-marked first failure take unmarked $i$ and nonadjacent marked $v$. Remove $N_G(i)$ from $N_G(v)$ and call the remaining nonremote points $P$. These are precisely the remaining possible penultimate vertices on paths of length three from $i$ to $v$. Then either

* $P$ contains an original bare neighbour of $v$, or
* two distinct points of $P$ are at distance at most three in $L_v-N_G(i)$.

Indeed all common neighbours are automatically excluded by the unmarked $i$. If the first alternative fails and the points of $P$ are mutually at distance at least four in the reduced link, their open neighbourhood union $S$ there is independent by triangle-freeness and the distance constraint. Give the old $i$ this $S$ and the remaining bare neighbours of $v$. Give its copy the reduced link outside $P\cup S$. Both extra sets are remote. The first row is bare, and only the second can cost marks. Every edge of the reduced link meeting $P$ hits $S$. All other edges are covered by $S$ or by the second row. The same projection works. If $P$ or $N_G(i)\cap P_v$ is nonempty the second row costs strictly less than $g(v)$. Otherwise use (3) as in the no-path case. This proves the alternative without any tie-break. It can require two paths even when $i,v$ already have distance two.


## 5. Common bipartite vetoes below the first cap

Let $H$ now be any graph of the same type with rank at most $k<C$ and order $M(k)-\ell$. Let $I$ consist of $p$ independent labels with pairwise disjoint neighbourhoods. Suppose $R$ induces a bipartite graph and has distance at least three from **every** label. For arbitrary old omissions $Y$, at least
$$
                              p-\ell-|Y|                           \tag{4}
$$
labels have an intrinsic $k$-set meeting $I$ just in that label and avoiding $Y\cup R$. The whole bipartite set costs zero omissions.

Take the exceptional labels $D$ and [duplicate them](CrossSites.md#4-no-hub-and-an-exact-rank-formula), joining each copy to every other original label. Join all original labels to $R_0$ and all copies to $R_1$. The cross edges remain bare because the shores are disjoint. The new veto edges are bare by remoteness, independence within each shore and the absence of edges within either layer of labels. Projection loses at most one vertex. A double selection excludes all other labels and copies and avoids both shores. After physically deleting $Y$, a surviving excess over $k$ would still contain a double selection, so its projection avoids $Y$ even if omitted labels had copies. This contradicts the definition of $D$. Smaller-cap comparison gives $|H|+|D|-|Y|\le M(k)$, proving (4).

[Checks](bipartite_veto.py) test the projection, the potential calculation, the paid rule and simultaneous avoidance. These are symbolic paper proofs. The remaining challenge is to force a contradiction when no useful bipartite veto reaches all actual blockers, in particular at short distances.
