# Paying for marked requests with a common deletion

**Results.** Delete a vertex of maximum marked degree in one minimum-marked first failure. Every remaining vertex belongs to an intrinsic maximum of the remainder. There is also a simultaneous version with a mark budget. The local exchange has a sharp Ramsey bound: if an adaptive deletion of $d$ points suffices for each selection, a single deletion of at most $M(d)$ points suffices for all of them. The bound is attained for arbitrary $d$ even with all residual obligations disjoint.

Use [the first-failure hypotheses](StructuralGuide.md), $M(d)=R(3,d+1)-1$, $M(0)=0$. A safe selection avoids bare edges and triangles. A marked edge belongs to a triangle. All witnesses below are recomputed in the specified graph.

## 1. The exact local price

Take a vertex $a$ of a four-clique-free graph $H$. Its link $L=H[N_H(a)]$ is triangle-free. Pick a row $J\subseteq V(L)$ and attach a fresh site just to $J$. This adds no four-clique. Every edge inside $J$ already has tip $a$, so no old mark changes. Write $I$ for the isolated points of $L[J]$, $P=J-I$ and $O=V(L)-J$. The added mark count is $|P|$.

An old safe set can accompany the site exactly when it misses $I$ and takes an independent subset of $P$. If it lacks $a$, inserting $a$ requires removing all selected isolates of $L$ and covering every selected link edge. We always include the isolates of $L$ in $J$. Doing so costs nothing and only helps. Then the worst number of removals is exactly
$$
              d_L(J)=\max_{S\subseteq P\ {\rm independent}}\tau(L[O\cup S]),       \tag{1}
$$
where $\tau$ is vertex cover number. Indeed every subset of the link is safe in $H$, since $a$ supports its edges and there are no triangles. Thus $O\cup S$ itself realises each test. This exactness concerns all compatible old selections, which need not be maxima.

In a selection already containing $a$ nothing must change. Otherwise the inserted point repays one removal, giving loss at most $(d_L(J)-1)_+$. This applies the [missing-request exchange](RequestExchanges.md) while allowing triangles through the new site.

## 2. A sharp common cover theorem

Delete $I$ from the link and discard all edges internal to $P$. Call the resulting graph $F$. Its edges are exactly the individual obligations that can occur in (1). A common deletion has minimum size $\tau(F)$. Put $d=d_L(J)$. Then
$$
                         d\le\tau(F)\le M(d).                     \tag{2}
$$

**Proof.** Take a maximum matching of size $h$ inside $O$. Remove its $2h$ endpoints, leaving an independent set $O'$. On the remaining bipartite graph between $O'$ and $P$ take a maximum matching of size $m$, with matched ends $W\subseteq P$. For any independent $S\subseteq W$ in the **original link**, the first matching and the matching edges at $S$ coexist in $L[O\cup S]$. Thus $h+|S|\le d$. Triangle-freeness gives $m\le M(d-h)$. Cover the residual bipartite graph by $m$ points by matching and cover duality. Therefore
$$
             \tau(F)\le 2h+m\le 2h+M(d-h)\le M(d),
$$
using disjoint union with $h$ edges. The reverse bound in (2) follows by restriction. No estimate on individual Ramsey jumps is involved.

**Rigidity at equality.** If $d\ge2$ and $\tau(F)=M(d)$ then $O$ is independent. Indeed for $h=d$ disjoint pentagons and edges give $M(d)>2d$, and for $0<h<d$ the [positive-cap merge](AdjacentClasses.md#1-choosing-the-pairs) gives $M(d)\ge M(d-h)+2h+1$. Hence $h=0$. Every maximum matching of $F$ now has $M(d)$ edges and its paid endpoints induce a triangle-free extremizer of rank $d$ in the original link. They have independence number at most $d$ by the proof above, and strictly less would violate strict growth of $M$. In particular this equality in a graph of safe rank at most $C$ requires $2M(d)\le C$, since the whole link is safe.

For $d=1$ this also gives a local test. Two disjoint obligations can coexist unless they both meet $P$ and their $P$ ends are adjacent there. Thus $d_L(J)\le1$ exactly when every disjoint pair is excluded in this way. Indeed a triangle-free graph with no disjoint pair of edges is a star up to isolates, or empty.

## 3. Mark cost versus splitting the link

Let $\rho_d(L)$ be the minimum $|P|$ for rows satisfying (1) with price at most $d$. Let $\beta_s(L)$ be the minimum total number of vertices in nonbipartite components after deleting at most $s$ vertices of $L$. Then
$$
                    \boxed{\beta_{M(d)}(L)\le\rho_d(L)\le\beta_d(L).}       \tag{3}
$$
For the lower bound delete a common cover from (2). The surviving paid points have no edges to the rest. The remaining graph outside them is bipartite with shores in $I,O$. For the upper bound omit the chosen $s=d$ deletion points from the row, keep every nonbipartite component of the remainder, and take one shore of each bipartite component, including all isolates. Originally isolated points may always be left undeleted and added to the row. Only edges meeting the deletion can still require a payment. This proves (3), including $\rho_0=\beta_0$ and $\rho_1=0$ exactly when one deletion suffices for bipartiteness (a zero-cost row leaves only a star in $O$, whose centre suffices).

**Sharpness at arbitrary scale.** Fix $d\ge1$, $m=M(d)$, and a triangle-free graph $Q$ on $m$ terminals of independence number $d$. Take a five-cycle with independent classes of size $m^2$, completely joined along the cycle. Partition one class into $m$ groups of size $m$ and join each terminal to its own group. Give each terminal a private neighbour and give that neighbour $t$ private leaves. These are all the edges besides the core and $Q$. The link is triangle-free, so it is realised by adjoining a universal vertex $a$.

Take as $J$ the core, terminals and leaves. Only the private neighbours are omitted. The residual obligations are precisely the $m$ disjoint terminal-to-private-neighbour edges. Their simultaneous price is $\alpha(Q)=d$ and their common price is $m$. The paid order is $5m^2+m$, independent of $t$.

Even deleting $m-1$ arbitrary points leaves an intact terminal and its private neighbour, with at least $t-(m-1)$ of its leaves. Its group still meets the connected core, which retains an odd cycle. Thus $\beta_{m-1}(L)-\rho_d(L)$ grows without bound for fixed $d$ as $t$ increases. The index $M(d)$ in (3) cannot be lowered uniformly. These are local controls, with degree-one leaves in the link. The cone cannot be a first failure by the singleton return price.

## 4. Consequences at first-failure order

Let $G$ have order $M(C)+1$ and globally minimum marks at the least failing cap. Delete a marked vertex $v$, put $H=G-v$, and let $\ell$ count the marks lost, including surviving edges stripped of their last tip. Any row in section 1 costing less than $\ell$ creates a graph of the old order with fewer marks. Consequently a safe $(C+1)$-set exists there and must use the site, since intrinsic safety in $H$ implies original safety. Thus $H$ has rank $C$ and
$$
         \rho_d(L_a)<\ell\quad\Longrightarrow\quad
         \max_{T\ {\rm safe\ in}\ H,\ a\in T}|T|\ge C-(d-1)_+.      \tag{4}
$$

Write $m_a$ for the marked degree in $H$, the number of nonisolated link points. Since $\beta_d(L_a)\le(m_a-d)_+$, the deficit through $a$ is at most $(m_a-\ell)_+$. In particular if $v$ had maximum marked degree in $G$, then **each remaining vertex occurs in some intrinsic $C$-set of $H$**. This includes nonneighbours tied with $v$ even when no extra mark was lost. The [full-copy argument](CommonRequests.md#3-the-two-order-tests) alone requires a strict cost saving. Here omitting one marked neighbour from the copy suffices, since that point can be exchanged for $a$.

More generally for any marked deletion, a point absent from every maximum requires at least $\ell$ vertices in nonbipartite link components even after **any** single link deletion. For a smaller extremizer of order $M(k)$ and intrinsic rank $k<C$, the same site argument needs no mark budget, by smaller-cap comparison.

### Direction of the failures

On marked vertices of $G$ draw $v\to a$ when no intrinsic $C$-set of $G-v$ contains $a$. Give that arc weight $r(v,a)$ equal to the positive deficit through $a$ there. Write $g(v)$ for the original marked degree, $u(v)$ for the number of edges whose unique tip is $v$, and $b(v,a)$ for the drop of marked degree at $a$ on deleting $v$. Equation (4) gives
$$
              r(v,a)+u(v)+b(v,a)\le g(a)-g(v).
$$
Indeed $\ell=g(v)+u(v)$ and $m_a=g(a)-b(v,a)$. Thus the relation is acyclic and the entire left side sums along any directed path to at most the difference of the endpoint degrees. In particular for every two marked vertices at least one survives in an intrinsic maximum after deleting the other.

A marked edge itself admits both directions of survival. Erasing $va$ gives a safe $(C+1)$-set containing both endpoints by minimum markedness (an old forbidden set lost under erasure must contain both). Delete $v$ from this selection. A newly bare selected edge would have needed $v$ as its only tip after the erasure, contradicting safety with $v$ selected. This gives the required maximum through $a$, and the other direction follows in the same way.

## 5. Several requests in one selection

In $H$ prescribe points $a_i$ pairwise at distance at least four. Choose prices $d_i$ with
$$
                         \sum_i \rho_{d_i}(L_{a_i})<\ell .
$$
Use a single site with the union of the corresponding rows. The links are disjoint and anticomplete across indices. Old marks stay unchanged, costs add, and the forced old $C$-set can be exchanged at all missing requests simultaneously. It yields **one** safe set through every $a_i$ of size at least
$$
                         C-\sum_i(d_i-1)_+ .
$$
No conflict uses two requested points and the exchanged vertices lie in their respective links. In particular arbitrary numbers of requests whose links become bipartite after one vertex deletion can coexist in a maximum under this distance hypothesis, even with only one mark to spend.

The proof also permits overlapping rows if their union induces a triangle-free graph of marked edges, each row isolate stays isolated in the union, and the requested points are independent. Charge the number of nonisolates of the union once. The original local tests remain valid on restriction, and repeated deletions are charged at most once.

[Checks](marked_requests.py) compare the adaptive and common prices with direct selections and test the family. The unresolved step is to force requests that let the deleted pivot return or otherwise pay a full reduction. The maxima supplied separately in (4) need not coincide.
