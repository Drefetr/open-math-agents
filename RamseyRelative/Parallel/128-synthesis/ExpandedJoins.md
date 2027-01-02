# Clearing the middle of a return join

The distance-two obstruction of [CubeJoins](CubeJoins.md) can be moved. Enlarge the two sets of contacts, erase **all** edges between them, then install bare edges. There is no separate payment for each promoted selection. Every original conflict newly permitted by the clearing has an endpoint on **each** side. This forces two large matchings even in a selection that was unsafe before clearing.

The resulting smaller-cap test allows a free choice of where to put the middle vertices. Its failure forces either many paths through the **remaining outside**, or a large internal edge bill. There are examples where every allowed addition on the old gates fails, even after deleting arbitrarily many middle points within the stated budget, while one enlargement pays a linear rank drop without any such deletion.

## 1. Two matchings after erasure

Let $G$ be four-clique-free at cap $C$. Safety excludes triangles and bare edges in the indicated graph. Open $U$, pay a further deletion $Y$, and put $H=G-(U\cup Y)$. Take two safe $m$-sets $P,Q\subseteq U$ in $G$. These can be complementary transversals from [ConflictCube](ConflictCube.md), but only these two returns need be certified. For each original forbidden clique in $P\cup V(H)$ touching $P$ choose one of its points in $H$, and likewise for $Q$. Suppose the respective chosen sets $X,Y'$ are disjoint. These are the gates. Full surviving neighbourhoods work if disjoint.

Choose **any** disjoint $A\supseteq X$, $B\supseteq Y'$ in $H$. Form $H_0$ by erasing every edge between $A,B$. Leave all points in place. For $1\le r\le m$ put $q=m-r+1$. Consider any intrinsically safe $T$ of size $C-r+1$ in $H_0$.

With shores $T\cap A$ and $P\cup(T\cap B)$, project every original forbidden clique in $T\cup P$ to one edge as follows.

* Through $P$, use its chosen gate and any literal of the clique in $P$.
* In $T$ alone, use any one of its erased crossing edges. An originally bare edge cannot become supported by deletion. An original triangle still present would be forbidden.

Every cover of these projected edges removes all original conflicts. Hence its size is at least $|T|+m-C=q$. By bipartite matching duality there is a matching of size $q$. Reversing the roles gives a second matching from $T\cap B$ into $Q\cup(T\cap A)$. Thus
$$
                        |T\cap A|,\ |T\cap B|\ \ge q .               \tag{1}
$$
Both conclusions hold for the same $T$ and every projection. The two matchings need not be disjoint. In particular we do not assert that $T$ itself was safe in $G$. The matching accounts for exactly the additional conflicts that arbitrary edge deletion could leave unpriced.

### Adaptive gates, including overlap

The disjointness assumption is dispensable if we pay for the missed tests. Fix arbitrary disjoint $A,B$ and the same clearing. For each $T$ as above, $T-A$ is originally safe, since it cannot contain an erased crossing edge. For an originally safe $P\subseteq U$, let $c_A(P,T)$ be the minimum number of points of $P\cup(T-A)$ to omit to make this union safe in $G$. Only conflicts through $P$ need covering. Define
$$
                    g_A(T)=\max_P (|P|-c_A(P,T)).
$$
Any menu of safe sets may be used, including all cube words. Over the full menu this is exactly the largest originally safe size in $U\cup(T-A)$ minus $|T-A|$. This uses the **frozen** rank, with all supports in $G$.

The first matching has size at least $g_A(T)-r+1$. Indeed remove the optimal cover from $P\cup T$, keeping all $T\cap A$. Every remaining original conflict touches $A$. A conflict using a literal can be projected onto that literal and an $A$ point. All other conflicts contain an erased edge as before. Apply the same cover argument. Independently use $g_B(T)$ for the other side. Thus throughout the paper one may substitute any positive common lower bound for
$$
            \min_T\min\{g_A(T),g_B(T)\}-r+1
$$
in place of $q$. There is no compatibility requirement on the two hypothetical returns, since the **same** $T$ must pass both bounds separately. The clearing and wiring cannot depend on $T$. For the repeated deletion argument, a bound for all initial $T$ persists by intrinsic monotonicity under vertex deletion of $H_0$, and the frozen costs on surviving sets are unchanged.

## 2. A smaller-cap reduction

Write $N=|A|+|B|$ and let $\Delta$ be the larger maximum degree within the two sets, using zero for empty graphs. For $S\subseteq A$, $D\subseteq B$ of size $q$, count the pairs in $S\times D$ with **no** common neighbour outside $A\cup B$ in $H$, writing $f(S,D)$. After clearing, these pairs are exactly the ones at distance at least three.

If either set has fewer than $q$ points we are done by (1). Otherwise a sufficient condition for an output of order $|H|$ and cap at most $C-r$ is
$$
 \min_{S,D} f(S,D)>
     8(\Delta+1)\log\left[\binom{|A|}q\binom{|B|}q\right].            \tag{2}
$$
One may restrict the minimum to matching images from §1, keeping both on one $T$. If there are no such $T$, clearing alone works.

Indeed use the eligible pairs as candidate bare additions to $H_0$. Two sharing an endpoint clash when the other endpoints are adjacent. There are at most $2\Delta$ clashes per candidate and no triangles among candidates. Select independently with probability $p=1/(4(\Delta+1))$, conditioning on no clash. Even after any other candidates are forbidden, the conditional probability of including an available candidate is at least $p(1-2\Delta p)\ge p/2$ by [CubeJoins §3](CubeJoins.md). Hence a rectangle is missed with probability at most $\exp(-pf(S,D)/2)$. The union bound and (1) give a single installation. No added edge is on a triangle, so no support in $H_0$ changes. The output is four-clique-free. This proves the reduction.

In a maximum-order least failure the bill remaining is
$$
                   b=L(C)-M(C-r)-|U|-|Y| ,
$$
where $M$ is triangle-free Ramsey order. For $b>0$ this reduction is impossible by smaller-cap comparison, even after any further $b-1$ vertex deletions. This uses the actual maximum order and no assumption on the excess. It does not assume that a cube obtained after an expensive initial deletion has a positive bill.

## 3. A price on every expansion

Assume $b>0$. Take any integer $h\ge1$, $s=\lceil q/2\rceil$, and call a point heavy if it has at least $h$ neighbours inside its own set. For **each** expansion there is a single $T$ as in §1 with at least one of the following properties.

* Some matching image on one side has at least $q-s+1$ heavy points.
* There are $s$ light matched points on each side with at least
$$
                       s^2-16hs\log(eN/s)                            \tag{3}
$$
  pairs joined by a two-edge path through the outside.

For the proof restrict the installation to eligible cells between light points. The clash degree is at most $2(h-1)$. As in (2) one installation hits every light $s$ by $s$ rectangle having more than $16hs\log(eN/s)$ eligible pairs. Its order forces a surviving selection. Choose any two matching images for it. Either one contains too few light points, or any $s$ light points in each prove the second conclusion. All outside paths are measured before installation. Their middle points need not be selected.

**Complete clearing of middle paths.** Suppose no outside point sees both sets. This is always achievable, for instance by $A=X$, $B=Y'\cup(N_H(X)-X)$, or by any partition respecting the gates. For
$$
                 16h\log(eN/s)<s                                    \tag{4}
$$
only the heavy alternative remains. It applies after any further deletion of fewer than $b$ vertices, using the surviving parts of the same expansion. Indeed the outside still cannot see both sides, the chosen gates still hit all intact records and $N$ only decreases. Consequently, with $t=q-s+1$,
$$
 |E(H[A])|+|E(H[B])|\ \ge\
             h(b-1)+\max\{ht/2,ht-\lfloor t^2/4\rfloor\}.             \tag{5}
$$
Delete one heavy point at a time for $b-1$ steps. These points charge $h$ fresh edges each. At the last step at least $t$ heavy points lie in one matching image. Their degrees count internal edges twice. The induced graph on the $t$ points is triangle-free by safety, so at most $\lfloor t^2/4\rfloor$ edges are counted twice. Indeed each edge has endpoint degree sum at most $t$ in that graph, so summing and applying Cauchy gives the bound.

This gives a direction for choosing the expansion. In particular with $s/\log(eN/s)$ growing, the internal edge price is $\Omega((b+q)q/\log(eN/q))$ even if arbitrarily many original crossing edges have to be removed. The necessary price is measured entirely inside the two expanded sets. If $A=X$ has maximum degree below $h$, the final heavy matching image must be on the expanded $B$ side. The charge can then be taken entirely there.

## 4. A family that needs the middle to change

Let $m=k^2$ and take $m$ disjoint literal pairs $x_i,y_i$, with pair edges. Partition the indices into $k$ groups of size $k$. Use $K\ge2$ batches. Each literal has one private option in each batch, adjacent to the literal. Its $K$ options form a bank. As in [CubeJoins §6](CubeJoins.md), use a full binary tree on the bank with an edge per internal node. Each end sees all options below the corresponding child. The two ends are fresh. No tree points see literals or other banks.

In each batch treat the $x$ and $y$ groups separately as $2k$ groups. Add one middle point per unordered pair of distinct groups, adjacent to all options of both groups in that batch. Give every middle point one pendant leaf. Add no other edges. This connected graph is triangle-free. Write $l=K\binom{2k}2$ for the number of middle points. Its cap is
$$
                             C=2mK+l .
$$
Each middle point and its leaf contribute at most one. In a bank, selecting zero options allows $K-1$ switch points, and selecting $j>0$ options allows $K-j$ switch points since exactly $j-1$ nodes branch in the pruned tree. A selected literal disallows all its options. Thus each bank including its literal pays at most $K$. Choosing all leaves and one option per bank attains the bound with the appropriate switches. Every transversal occurs in a maximum by using the chosen literals instead of those bank options.

Open the $2m$ literals. All options are compulsory gates, since their contacts to literals were bare. Take the $x$ options for $X$ and the $y$ options for $Y'$. Every two distinct options in one batch have a common middle neighbour, including within a group. After any deletion of fewer than $K$ middle vertices some batch is untouched. The selection using its options, all leaves and the corresponding switches is still of size $C$. No allowed bare addition between options of that batch is possible, and the selection uses no other options. Thus even allowing additions **within** the gate shores, every distance-three installation confined to these gates fails. This statement concerns deletion of middle points only.

Now take $A=X$ and $B=Y'$ together with **all** middle points on the $B$ side. No outside point sees both. The internal maximum degree is at most $2k$. Take $r=\lfloor m/2\rfloor$. For any fixed polynomial $K=K(m)\ge2$, (2) holds for all sufficiently large $m$ as $q^2=\Theta(m^2)$ and the right side is $O(m^{3/2}\log m)$.

There is also a deterministic full drop for **arbitrary** $K$. After clearing, join the two option banks of each literal pair completely. No triangle is created since both banks are independent, have no common neighbour after clearing, and the bank pairs are disjoint. At most one bank per pair can be active, giving cap at most $C-m$. Use one option per $x$ bank and all leaves to attain it. The controls are below extremal order and impose no limitation on changes outside the specified gate domain.

The general gap is finding an affordable expansion with small internal price, or exploiting the matching witnesses in a dense expansion. [Checks](expanded_joins.py) verify the cleared matching property, test the physical output and compare the two masks.
