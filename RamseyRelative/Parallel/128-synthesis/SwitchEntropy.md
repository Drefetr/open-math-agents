# Ramsey prices for simultaneous switches

[AdaptiveExchanges](AdaptiveExchanges.md) charges the number of paired vertices one candidate has to switch. A long propagation chain can exhaust that bound. Here a whole component can switch at once. The cost for one candidate depends on **how many components need specified choices**, even if these choices change almost all representatives. More generally we can charge only components on which candidates actually disagree.

The main application is a test for obtaining three disjoint link edges per owner. It treats arbitrarily long chains and cycles. In the absence of the allocation it forces short mixed contacts, many five-cycle links, or logarithmic information on the required switches. We do not exclude all three alternatives.

## 1. A simultaneous price for any partition

Use a cleared cut with safe maximum $S$ of size $C$ and exterior $O$. All mixed conflicts are original triangles with two points of $S$. Take distinct pairs $i,t_i$ for $i\in B\subseteq S$, with $it_i$ an actual edge and all $t_i$ in one originally safe $T\subseteq O$. Put $J_y=G[N(y)\cap S]$. Drop any indices and write $I$ for the remainder, $s=C-|I|$. Partition $I$ into blocks so that for every $i\in I$ the block containing $i$ covers $J_{t_i}[I]$.

For each block independently choose either all its representatives $t_i$ (bit one) or all its base points (bit zero). Every resulting set of $C-s$ points is safe by the cover hypothesis. For $x\in O-T$ define

* $D_x$ to be the blocks containing an index $j$ with $xt_j$ an edge,
* $\mathcal P_x$ to be the family of sets of blocks occupied by the endpoints of each edge of $J_x[I]$. These sets have size one or two.

Require zeros on $D_x$ and a one in each member of $\mathcal P_x$. These instructions are feasible unless some edge of $J_x[I]$ has **both** endpoints in blocks of $D_x$. Call this event a collision. For any bit vector let $X$ be all candidates obeying the instructions. Every originally safe subset of $X$ can join the chosen points. Indeed it is anticomplete to the chosen exterior representatives, and all mixed triangles with the retained base have been excluded. Consequently, at the least failing cap and for $s<C$,
$$
                          |X|\le M(s).                              \tag{1}
$$
Intrinsic safety on $X$ implies original safety. No independence estimate or distribution of maxima is required. The zero instructions are sufficient and may rule out otherwise legal marked adjacencies.

**Entropy bound.** Take any nonempty collection $P$ of candidates without collisions. For each $x\in P$ choose any set $A_x$ of blocks outside $D_x$ hitting $\mathcal P_x$. Write $a_j,b_j$ for the numbers of candidates choosing block $j$ in $A_x,D_x$ respectively. With natural logarithms put
$$
 H(a,b)=a\log((a+b)/a)+b\log((a+b)/b)
$$
with zero terms omitted. Then
$$
 \boxed{\quad |P|\log(|P|/M(s))\ \le\ \sum_j H(a_j,b_j)
                 \ \le\ H\left(\sum_j a_j,\sum_j b_j\right).\quad}  \tag{2}
$$
If $s=0$ no such candidate exists. For the proof choose bit one with probability $a_j/(a_j+b_j)$ on each used block. The event of meeting the specified instructions for $x$ has probability at least the product of the corresponding probabilities. Their sum over $x$ is at most $M(s)$ by (1), while the geometric mean of the products is $\exp(-\sum_j H(a_j,b_j)/|P|)$. This proves the first inequality. Concavity of binary entropy gives the second. In particular arbitrarily many common instructions cost zero when no candidate requests the opposite value.

For **any** distribution on admissible joint switches the sum of candidate acceptance probabilities is at most $M(s)$. The product choice proves a convenient explicit bound. It works after choosing the pairing, the partition, the candidates and all the covers on the same graph.

### Charging only original conflicts

Fix a candidate pool before testing collisions. The following smaller sets of zero instructions also work. List the original forbidden sets meeting both this pool and the exterior representatives on $I$. For each choose one of its candidates $x$ and one of its representatives $t_j$, and put the block of $j$ in $D_x$. Use the union of these charges, counting repeats once. In particular a bare pair gives no choice, a triangle with two representatives allows either block, and a triangle with two candidates can be charged to either candidate. Make all choices simultaneously. Any conflict surviving inside the chosen points and an accepted candidate subset would have had its charged candidate accepted and its charged representative present, which is impossible. Thus (1) and (2) still hold. This also works with redundant instructions from the adjacency rule.

One can instead exempt any set of triangles with two candidates, joining their candidate pairs in an auxiliary graph. For a proper colouring with $k$ colours, apply (1) to each colour separately after a switch. Thus (2) holds with $kM(s)$ in place of $M(s)$, losing only $\log k$ per candidate. The graph and colouring are fixed before switching. All charges use original witnesses, including when the pairing was obtained by dropping vertices.

## 2. Arbitrary chain lengths at width three

Greedily reserve three disjoint link edges for each of $m$ distinct owners in $T$, keeping all edges a matching, until stuck. Remove those owners and their $6m$ base endpoints. Every remaining link on the remaining base has matching number at most two. It has a cover of size at most two by König unless it contains an odd cycle. The base is triangle-free, so such a cycle must have length five. No chord is possible and any other edge gives a matching of size three, even if it meets the cycle in one vertex. Thus the exceptional links are exactly five-cycles with possible isolates. Set aside their $z$ owners.

Choose a cover of size at most two of each other link using only nonisolated vertices. For any subset of these owners the union of their covers has size at least their number minus $6m$, since they can accompany the remaining uncovered base. Hall with $6m$ dummy points supplies actual pairs with
$$
                       C-|B|\le d+7m+z,\qquad d=C-|T|.
$$
On the paired indices direct each $i$ to the other point of its cover if present and paired. The undirected graph has at most one cycle per component. Every partition obtained by deleting indices and taking the remaining components meets Section 1's hypothesis, since omitted base points need no coverage.

For every positive integer $L$ one can delete at most $2|B|/(L+1)$ indices leaving components of size at most $L$. Break one cycle per component larger than $L$ if needed. Root the resulting large trees and repeatedly delete a deepest vertex with current subtree order above $L$, setting aside its child subtrees. Each deletion accounts for at least $L+1$ new points. Hence we can use (2) with
$$
                     s\le d+7m+z+2C/(L+1).                         \tag{3}
$$
No original reachability bound is needed. The same argument works for any pairing and cover width if a suitable small separator of the graph joining indices to their cover points is available.

## 3. Consequences at Ramsey order

Suppose $|O-T|=\Omega(C^2/\log C)$ as in [FreeExchanges](FreeExchanges.md), and $s=O(C^{1-\epsilon})$ for fixed $0<\epsilon<1$. On **every** collision-free $P$ of size $\Omega(C^2/\log C)$,
$$
 \sum_j H(a_j,b_j)\ge (2\epsilon-o(1)) |P|\log C.                \tag{4}
$$
This follows from (2) and classical Ramsey growth. Choose $A_x$ as all blocks outside $D_x$ containing a neighbour of $x$ on the retained base. Then $\sum a_j,\sum b_j\le C^2$ by the degree bound. Both totals must be $\Omega(C^2)$, since $H(u,1)\to0$ as $u\downarrow0$. The same applies to the totals **restricted to blocks used in both directions**, by dropping the zero terms before applying concavity. In particular the number of indices inside such blocks is $\Omega(C)$. For any fixed choice of the instructions a positive proportion of candidates each have $\Omega(\log C)$ distinct negative blocks and $\Omega(\log C)$ positive ones simultaneously, as follows.

If no such proportion existed, split the candidates according to which count is small. More explicitly, for $|P|\ge\eta C^2/\log C$ choose $c>0$ sufficiently small in terms of $\eta,\epsilon$. Neither count can be below $c\log C$ on a subfamily of size at least $|P|/3$, by applying (2) to that subfamily with one average at most $c\log C$ and the other at most $(3/\eta)\log C$. This also holds for any choice of minimal positive instructions.

**Collision alternative.** If $\Omega(C^2/\log C)$ candidates collide, then $\Omega(C/\log C)$ pairs $(i,j)$ disjoint in their indices and lying within blocks have
$$
             |N(i)\cap N(t_j)\cap(O-T)|=\Omega(C/(L\log C)).
$$
Each colliding candidate witnesses two such contacts before thresholding, one from each endpoint of an actual link edge. The two terminal indices can coincide, but $i\ne j$ since exterior points seeing the same base point are nonadjacent. Each contact follows an undirected path of length at most $L-1$ in the remaining cover graph.

To check the count, assign each colliding candidate to one such pair. There are at most $CL$ possible pairs. Discard lists shorter than half the average over this upper bound. At least half the candidates remain. Each index occurs in at most $2C$ assignments, by the degrees of its base point and representative. Greedy disjoint selection therefore gives $\Omega(C/\log C)$ pairs. The retained lists are disjoint and each is independent because its members share a base point.

Thus at $L=\lceil C^\epsilon\rceil$ with $d=O(C^{1-\epsilon})$, either $m+z$ exceeds $C^{1-\epsilon}$ or the collision alternative or (4) holds on a positive fraction. This works with the conflict charges throughout, including with $k=C^{o(1)}$ colours, since every charged incidence is still an actual edge. In particular a repeated contact in the collision alternative now has an original bare or triangle witness for each assigned candidate.

**Conditional width-three theorem.** Suppose $d,z=o(C^{1-\epsilon})$. If on a pool of size $\Omega(C^2/\log C)$ one can charge the conflicts with $o(C^2)$ distinct candidate–block incidences and only $o(C^2/\log C)$ collisions, then $m=\Omega(C^{1-\epsilon})\gg d$. Indeed otherwise (3) gives (4) on the collision-free remainder, contradicting the negative instruction bound. A sufficient condition for few collisions is that all off-diagonal codegrees above be $o(C^{1-\epsilon}/\log C)$. These hypotheses have not been proved automatic. The argument concerns three edges per owner in one safe selection and supplies no order gain by itself.

[Checks](switch_entropy.py) test the price and the separator construction. These are paper results.
