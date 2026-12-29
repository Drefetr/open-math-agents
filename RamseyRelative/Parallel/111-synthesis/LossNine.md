# A full two-centre return costs at least ten at cap thirteen

This paper deduction combines 95, 104 and 108. The last signing step also has a [Lean proof](Bridge111.lean). Use [Bridge](Bridge.md) for notation. Recompute markings on the remainder unless specified otherwise.

## 1. The hypotheses

In a least-cap failure of order $M(C)+1$, delete nine vertices leaving $A$ with intrinsic cap at most $q=C-2$. Consider two applications.

* In the **ambient** case $\rho(A)\le q$.
* In the **full-hit** case fix a marked edge $xy$ and delete both endpoints, their bare neighbourhoods, a hit $H$ of every tip record and a cover of the remaining supported links as in 95 §1. Thus any $(C+1)$-set without an original bare edge, all of whose triangles contain $xy$, must include a common neighbour in $H$. For $i=x,y$ no edge of $A[N(i)]$ may have a witness in $G$ other than $i$. These conditions imply the intrinsic cap. Otherwise adjoin $x,y$ to an intrinsically safe $(q+1)$-set in $A$. Any selected link edge would need a witness in $A$, contrary to the cover. This gives a record avoiding $H$.

At $C=13$ **neither application is possible**. This applies to every joint deletion of 95 §1 and each ambient row of 103, Pairs §2. It requires no equality in a sum of charges. The weaker support-based deletions of 99 need a separate check of the hypotheses.

By smaller-cap comparison and two four-point gains,
$$ M(q)\ge |A|=M(q+2)-8\ge M(q). $$
Thus both consecutive gains are four. By 108 §§1–3 and 7 every triangle-free extremizer at $q$ is edge-critical. Erasing any edge admits an independent $(q+1)$-set. If $A$ is signable, keep its bare edges on both sides and divide its marks according to **any** good signing. Both sides are such extremizers. Each mark must be the unique edge of its sign on some triangle. Otherwise deleting it from its side still hits every triangle and every bare edge, contradicting criticality. Distinct marks need distinct minority triangles.

## 2. A small signable remainder

**Lemma.** In a $K_4$-free graph admitting a good signing, if every mark is a minority edge somewhere in every good signing, there are zero or at least 39 marks.

Let $H_0$ consist of all marks on their support, nonempty with at most 38 edges. Each link has at least as many edges as vertices since each spoke needs a different minority triangle. By triangle freedom the minimum degree is at least four.

Given a proper five-colouring of $H_0$, put the five labels on a pentagon. Sign by sides versus diagonals. Both colour graphs are triangle-free. For any fixed pair of labels exactly one of the remaining three can make this pair the minority. Permuting labels forces every edge to have witnesses from all three other colours. In each link there are four nonempty classes and each vertex meets the other three. A singleton class would be adjacent to all vertices of the other classes, which have edges between them, contradicting triangle freedom. Thus the minimum degree is at least eight. By the $K_4$-free edge bound there are at least twelve vertices, needing at least 48 edges.

Here are details excluding chromatic number at least six. At each threshold $k$ take a vertex-minimal induced subgraph reaching it. Such graphs have chromatic number $k$ and minimum degree at least $k-1$.

1. A $K_4$-free graph with independence at most two is four-colourable. Its complement $F$ is triangle-free of independence at most three, on at most eight vertices. Pair along a matching leaving at most $8-|F|$ vertices unmatched. Through six vertices use a maximal matching and parity. At seven or eight vertices, failure by Tutte–Berge gives a set $S$ with at least $|S|+3$ or $|S|+2$ odd components of $F-S$, respectively. There are at most three components by independence. Three odd components exhaust independence, so each must be a singleton, impossible. Two require eight vertices and $S$ empty. At most one component can have independence two, so together they have at most $5+1$ vertices.
2. A $K_4$-free graph of chromatic number at least four has at least six vertices and ten edges. At order at least seven in the minimal graph use minimum degree three. At order at most six its complement has maximum degree at most two and independence at most three. Each path or cycle component has clique partition number equal to independence except a five-cycle. Thus four colours require a five-cycle and an isolate, giving the pentagonal wheel.
3. Chromatic number at least five requires at least ten vertices and 22 edges. Delete an independent triple in a minimal such graph. This removes at least twelve edges, leaving a graph as in step 2. At order nine the remainder must be that wheel. None of the deleted vertices can see the centre, since with it they could see at most two rim vertices each. Hence the centre extends the triple, and deleting this four-set leaves only five vertices needing four colours.
4. Take a six-critical induced subgraph $B$ on $n$ points. Removing an independent triple gives $n\ge13$ and $e(B)\ge37$. No independent four-set exists since removing it costs at least twenty edges and leaves at least 22. Hence $\Delta(B)\le8$ by triangle-free links. Every vertex has at least four nonneighbours, including a nonadjacent pair, so belongs to an independent triple. Its degree is at most six since $38-22-2\cdot5=6$.

There is at most one spare edge and no further active vertex by minimum degree. In $H_0$ the degrees therefore lie in $\{5,6,7\}$. With counts $n_i$ and $e=e(H_0)$ we have $n_5-n_7=6n-2e\ge2$. Mantel in each link gives
$$
 3\#\{\text{triangles}\}\le\sum_i n_i\lfloor i^2/4\rfloor
 =3e-\tfrac32(n_5-n_7)<3e .
$$
This contradicts the minority requirement.

## 3. Coupling both sides to the original links

At $C=13$, $q=11$. The 66-point witness at thirteen and 108, Endpoints §5 give $m=|A|=58$ or 59. By 104 every unsignable domain at eleven has at most 48 vertices. Thus $A$ admits a good signing. The two sides each have at least $f=300$ or 316 edges respectively. Neighbourhood safety gives $\Delta(A)\le11$. **On these same labels** the number of marks is at most
$$
 2e(A)-2f\le 2\lfloor 11m/2\rfloor-2f=38\text{ or }16.
$$
The [independent arithmetic check](edge_floors.py) gives both edge floors. Section 2 forces $A$ itself to be triangle-free.

The remaining argument works at **any** $q\ge7$ under the two four-point gains whenever $A$ itself is triangle-free. Suppose $uv$ is an edge in $A$ with at least two witnesses in the original graph. Edge criticality gives a $(q+1)$-set with $uv$ its only edge in $A$. This set is ambient-safe, excluding the ambient case. In the full-hit case adjoin $x,y$. Neither $xuv$ nor $yuv$ can be a triangle by the surviving link condition and the second witness. There is no bare conflict. Hence this is a record avoiding $H$, again impossible.

Take an edge-minimal unsignable witness $Q$ in $G$. Every edge of $Q$ has at least two tips in $Q$ (otherwise extend a signing across it). Consequently the nine deleted vertices cover all its edges. There is a supported $v$ off the cover since the support has at least 19 points. Its neighbourhood in $Q$ is triangle-free, contains at least eight vertices and lies in the cover. Its complement is also triangle-free, consisting of an independent set and at most one other vertex. Sign edges by whether their ends lie in the same part. Every triangle splits. This contradicts unsignability. The theorem in [Bridge111.lean](Bridge111.lean) proves exactly this last implication.

Thus any remaining loss-nine full-hit or ambient obstruction has $C\ge14$. At fourteen the remainder is again signable by 104 at twelve, and needs **at least 39 intrinsic marks**. More generally this alternative holds at every signable remainder in the two applications. No argument here selects a cheap row or proves $M(13)\ge M(11)+9$.
