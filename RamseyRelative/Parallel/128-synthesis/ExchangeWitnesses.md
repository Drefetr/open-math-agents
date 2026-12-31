# Small witnesses for simultaneous exchanges

**Result.** When a row fails to allow a common maximum through independent requests, the failure is witnessed on at most $2b+2$ selected points, where $b$ is the number of requests activated there. Every nonempty subset of those $b$ requests needs strictly more deletions than its size to deactivate. The same bound holds when filling all requests and returning one deleted pivot. It is sharp for the local exchange. Allowing the returned points to be chosen adaptively gives a different witness with a matching condition for **every** projection. All witnesses are extracted from one actual selection for the chosen opening.

## 1. Two ways to pay for a return

Work in one minimum-marked first failure $G$ at order $M(C)+1$ with [the usual hypotheses](StructuralGuide.md). Delete a nonempty set $D$ touching a mark, and use $H=G-D$ with intrinsic witnesses. On $|D|$ fresh sites use a triangle-free graph $Q$. Attach independent rows in $H$ disjoint across site edges. All new edges are bare. Hence as in [Request exchanges](RequestExchanges.md#5-a-simultaneous-order-test), there is a nonempty independent site set $I$ of size $r$ and a single intrinsically safe $T$ in $H$ of size at least $C+1-r$ missing the union of the selected rows. One may take $r\le d$ when $|D|\le M(d)$ by choosing the site graph inside a triangle-free extremizer.

Take any old requests $A\subseteq V(H)$ and possible returns $P\subseteq D$ with $A\cup P$ independent in $G$ and $p=|P|\ge r$. These choices may depend on $I$. Set $S=T-A$. For $W\subseteq S$ and $a\in A\cup P$ form a family $E_a(W)$ on $W$:

* a singleton for each original bare neighbour of $a$ in $W$,
* a pair for each edge in $W$ making an original triangle with $a$.

Use $G$ for all these conflicts. Write $B(W)$ for the points of $A$ with nonempty family, $b(W)=|B(W)|$ and $\delta=p-r+1$. No member of $B(S)$ belongs to $T$. In particular $|T|\le |S|+|A|-b(S)$.

Write $c_W(J)$ for the transversal number of the union of families indexed by $J$. The two deletion prices are
$$
 f(W)=c_W(A\cup P),\qquad
 g(W)=\min_{J\subseteq A\cup P}\big(|(A\cup P)-J|+c_W(J)\big).
$$
The first fills all requests and returns, dropping only exterior points. The second may omit any requested or returned points too. Equivalently $g$ is the transversal number of all original conflicts on $W\cup A\cup P$, since $W$ is safe and each conflict there uses exactly one label from $A\cup P$. Independence of the pool is essential for this description.

For **both** prices $q=f,g$ we have
$$
             q(S)\ge |S|+|A|+p-C\ge b(S)+\delta .                    \tag{1}
$$
Indeed $|S|+|A|+p-q(S)$ points can be kept safely in $G$. Thus finding for every possible $I$ a pool for which no compatible exterior contains the witness below contradicts a first failure. The initial site graph and rows must be common. Pools and witnesses for different choices need not agree.

There is also a pure common-maximum application. Take a rank-$k$ host in either order case of [Request exchanges, section 1](RequestExchanges.md#1-paying-for-a-change-of-selection), an independent avoiding row and an independent request $A$ disjoint from it. Use intrinsic host conflicts, no $P$, and a maximum $T$ missing the row. If even the best selection through $A$ missing the row has size at most $k-d$ for $d>0$, then (1) holds for $f$ with $\delta=d$. Here one must force all requests. Allowing their omission would lose the implication.

## 2. Strict expansion within one selection

Choose an inclusion-minimal $W\subseteq S$ with $q(W)\ge b(W)+\delta$. Write $B=B(W)$, $b=|B|$ and $t=b+\delta$. This witness is nonempty. Deleting one exterior point costs at most one unit of either price. Consequently
$$
 q(W)=t,\qquad q(W-w)=t-1,\qquad B(W-w)=B
                    \quad(w\in W).                                  \tag{2}
$$
Indeed minimality gives $q(W)-1\le q(W-w)\le b(W-w)+\delta-1\le t-1$.

For **every** nonempty $K\subseteq B$,
$$
                        c_W(K)\ge |K|+1.                            \tag{3}
$$
A cover $Y$ of these records is nonempty. Its deletion deactivates at least $|K|$ requests. Therefore $t-|Y|\le q(W-Y)\le t-|K|-1$. In particular each active old request has two disjoint records on this very set. For singleton records this follows by missing the singleton with another record. For pairs, a pairwise intersecting triangle-free graph is a star, and the pairs at one request lie in its triangle-free link. Thus separate failures of individual [marked row tests](MarkedRequests.md) are insufficient.

The argument works for any compatible selection obtained by enforcing extra restrictions on $T$, provided the same lower bound on its size is available. For example for a single opening the [marked site rule](MarkedRequests.md#1-the-exact-local-price) can replace the independent row when its mark cost is below the saving. The witness must then also miss the row isolates and contain no selected row edge.

## 3. A sharp linear bound when filling the pool

For $q=f$ let $U$ be the singleton points of the union of records. Then
$$
                         |W|\le 2t-|U|.                            \tag{4}
$$
After paying $U$, the pairs outside $U$ form a graph $F$ on $W-U$ of cover number $t-|U|$. By (2) deleting any of its vertices lowers the cover number by one. Equivalently every vertex is missed by some maximum independent set of $F$.

Here is a short proof of the needed graph bound. Fix a maximum independent set $L$ of $F$. For any other maximum $L'$ put $X=L-L'$ and $Y=L'-L$. Then $N_L(Y)=X$ by independence and maximality, and $|X|=|Y|$. Process such pairs until the $X$ sets cover $L$. At each step the old points of $Y$ have neighbours in the union of earlier $X$ sets. They need at least their own number of neighbours there, since replacing their neighbours in $L$ cannot improve $L$. Hence the number of new points of $Y$ is at least that of new points of $X$. So $|L|\le |V(F)-L|$, giving (4).

For sharpness take $b\ge1$ old labels and one deleted pivot, jointly independent, each adjacent to every endpoint of $b+1$ disjoint edges, with no other edges. Use $r=p=1$. The endpoints are intrinsically safe after the pivot deletion, with the old labels as tips. All endpoints together have price $b+1$ and activate all $b$ labels. Every proper subset either contains no edge or has price at most $b$ with all labels active. Thus all $2b+2$ points are required. This is a local example below first-failure order.

## 4. Optional returns and simultaneous matchings

Now $q=g$. Keep just the labels $B\cup P$. For **each** record choose one point of that record, joining the label to that point in a bipartite graph. Make all choices independently. Then
$$
                 g(W)=\min_{\text{projections}}\nu ,                \tag{5}
$$
where $\nu$ is maximum matching size. Any projected vertex cover hits the underlying conflicts. Conversely project each conflict whose label is missed by an optimal transversal to a point of the transversal and project the rest arbitrarily. Use bipartite matching and cover duality. In particular **every** projection admits a matching covering all $B$ and at least $p-r+1$ labels of $P$. First match $B$ by (3), then augment to maximum size without uncovering matched vertices. The extra neighbour in (3) even permits saturating $B$ after forbidding any one point, though this alone does not preserve the return count.

Every $w\in W$ has a specific role. By (2) choose a minimising projection after its deletion. Restore the lost records, projecting all of them to $w$. The resulting graph has matching size exactly $t$ and every matching of that size uses $w$. Moreover a Hall-deficient set after deletion with deficiency $r$ must use at least $r$ labels in $P$, by (3) restricted away from $w$. Such a set exists since there are $b+p$ labels and matching size $t-1$ after deletion. This statement allows the projection to depend on $w$.

The linear proof in section 3 used a graph. Here the conflicts can have size three. A general finite bound is
$$
                   |W|\le 2\binom{t+2}{3}.                          \tag{6}
$$
Take a minimal subfamily of conflicts still requiring $t$ points. It uses every point of $W$ by (2). For each of its edges $e$ there is a cover $Y_e$ of the other edges of size $t-1$ disjoint from $e$. In a uniform random ordering the events that all of $e$ precedes all of $Y_e$ are pairwise disjoint, since $e$ meets $Y_f$ and $f$ meets $Y_e$ for $e\ne f$. Each has probability at least $1/\binom{t+2}{3}$. Each edge uses at most two exterior points. This proves (6) without asserting sharpness.

## 5. Coupling arbitrary pools at a single deletion

Let $v$ have maximum marked degree and put $H=G-v$. Prescribe any vertex $a$ in $H$, or any group $K$ guaranteed in a common maximum by [Marked requests, section 5](MarkedRequests.md#5-several-requests-in-one-selection). Take $K=\{a\}$ in the single case. For **every** family of independent sets $A_i$ of nonneighbours of $v$ (excluding $v$ itself), use $P=\{v\}$, $r=1$ and any choice of price for each pool. There must exist witnesses $W_i$ as above, with
$$
 W_i\cap A_i=\varnothing,\qquad B_i(W_i)\cap K=\varnothing,\qquad
 K\cup\bigcup_i W_i\ \text{intrinsically safe in }H,\quad
 \left|K\cup\bigcup_i W_i\right|\le C .
$$
Indeed take the one maximum $T$ of $H$ through $K$ before choosing any of the pools. The proof of (1) only needs $|T|=C$ here. Every activated old request must be absent from $T$. In particular even the labels activated in one witness must be absent from **all** the others. One can further require the union to have no mixed original conflict with the actually selected old requests. This makes incompatibility across different pools a sufficient contradiction, even if each pool separately admits a small obstruction.

There is a direct exclusion rule for the forced test. Discard every candidate in $H-A_i$ that cannot occur together with $K$ in an intrinsically safe set. Keep only records that can coexist with $K$, taking compatibility in $H$ but recording conflicts in $G$. Starting with these exterior points, repeat the following step. If an old label has no two disjoint records left, forbid every one of its records as a subset of a witness, by (3). Remove any other record containing such a forbidden set, also at the pivot. Keep the prohibitions in force. If no record at $v$ remains, a forced witness cannot exist. If a record at $v$ remains, these tests are only necessary. In particular the size and compatibility conditions alone do not certify extension of a proposed union to a maximum.

## 6. A joint obstruction distinct from separate losses

Join $b\ge2$ independent old labels and a pivot to all endpoints of **$b$** disjoint edges instead of $b+1$. A single old label can incur $b$ disjoint blockers, yet jointly whenever an edge is selected all $b$ old labels are missing and pay for every deletion, including the pivot's blockers. The empty-edge case is free. Thus the forced exchange always succeeds on this region. In the sharp example of section 3, in contrast, even the optional exchange fails on the full endpoint set, since omitting $j$ labels still leaves the whole matching unless every label is omitted.

The distinction between the two prices also matters. Give the pivot $b+1$ private disjoint edges with separate supporting tips, and take $b$ old labels isolated from the endpoints. To make the old labels active, give each its own additional disjoint edge with a private tip as well. Take all endpoints as $S$, omitting the tips. Then $f(S)=2b+1$ but $g(S)=b+1$. Removing the old labels' edges from the example altogether gives $f(S)=b+1$, $g(S)=1$. The latter still obstructs one return with $r=1$. For a strict decision separation instead take two possible pivots with $r=1$, one seeing every private edge and one isolated. The second can always return, although forcing both can cost arbitrarily much. These controls test only the local comparison.

[Checks](exchange_witnesses.py) compare both deletion prices with direct selections and test the projection and size assertions. The unresolved issue is to force an opening and rows excluding the simultaneous witnesses at Ramsey order.
