# Decoding a Ramsey selection after the classes are known

**Outcome.** A same-order triangle-free comparison can use a different representative of a class in different selections. Section 2 gives a sufficient theorem in terms of paths and the original forbidden cliques. Section 3 separates this from **every** fixed bijection, even allowing a different triangle-free comparison graph. Section 4 gives the exact obstruction for a fixed class graph when decoding is unrestricted. The missing step is a choice theorem for the classes and graph. A separate global entropy approach fails at a linear estimate (section 5).

These are symbolic paper results for the four-clique-free version. No recurrence, smaller-cap hypothesis, minimal markedness or contact change is needed. The general comparison remains open.

## 1. A direct use of Ramsey order

Let $M(C)=R(3,C+1)-1$. In a finite simple $K_4$-free graph $G$, the forbidden sets are bare edges (edges in no triangle) and triangles. A safe set contains none. Put $n=|G|>M(C)$ and $r=C+1$. We seek $r$ safe vertices.

Partition the vertices into pairs labelled $(i,0),(i,1)$ with just one singleton $(i,0)$ if $n$ is odd. On the **classes** choose a graph $F$ with edge labels $p_{ij}\in\mathbb F_2$. Form a comparison graph $H$ on the $n$ positions. Join the two positions of every pair. Between adjacent classes join exactly the positions for which
$$
                         b_i+b_j\ne p_{ij}.
$$
A class set $X$ is balanced when the sum of labels on every cycle of $F[X]$ is zero.

* $H$ is triangle-free exactly when every triangle of $F$ has sum zero. A triangle cannot use both positions of one class. Three cross violations are consistent exactly when the three labels sum to one. A common flip respects all equations and can fix the singleton.
* Independent sets project to balanced sets of the same size, and every balanced set lifts. Assign a root bit per component and propagate along paths. Cycle consistency makes the result well-defined. Only the component containing the singleton has its root choice fixed.

Therefore for **any** such triangle-consistent labelling Ramsey order supplies a balanced $X$ of size $r$. The independent set is used only to obtain $X$. One may change all its bits, even abandon the parity constraints, provided the final representatives are safe. This last freedom distinguishes a comparison of cardinalities from a pointwise containment of independence systems.

## 2. A sufficient decoding theorem with conditional choices

Here we keep the parity equations when reselecting bits. Ignore any original forbidden set using a repeated class or containing an edge of $H$. It cannot occur in a lift. For each remaining forbidden set $f$, choose one of its positions $(i_f,b_f)$, called its port, and record the set $D_f$ of its classes. Require that bit to be **avoided only when** $D_f\subseteq X$. Include a record for the nonexistent bit 1 at the singleton with support just its own class.

**Path test.** For every pair of records and every induced path $P$ in $F$ from $i_f$ to $i_g$, including a trivial path at a common class, form
$$
                  U=V(P)\cup D_f\cup D_g.
$$
Whenever $|U|\le r$ and $U$ is balanced require
$$
                       \sum_{e\in P}p_e=b_f+b_g.                    \tag{1}
$$

**Theorem.** This test is necessary and sufficient for satisfying the designated avoidances on every balanced set of size **at most** $r$. In particular passing it proves a safe $r$-set at $n>M(C)$. It is enough to choose one port per record satisfying all pairwise tests simultaneously.

**Proof.** Necessity follows by using $U$ itself, since both designated bits must be complemented. Conversely take any balanced $X$ in range. Two active records in a component are joined by a shortest path in $F[X]$, induced also in $F$. Its union with their supports is balanced, being contained in $X$. Thus all requested bits in this component agree after propagation from a root. Fix the flip accordingly, choosing freely in a component without requests. Every original forbidden set on the selected classes is now excluded. Apply section 1. The test can reject cases that admit a decoder only at size $r$ or use different designations on different sets.

**Activation matters.** On the five-cycle with all labels one take three disjoint original bare edges, leaving unused vertices isolated.
$$
 \{(0,0),(1,1)\},\qquad \{(0,1),(2,0)\},\qquad \{(1,0),(4,1)\}.
$$
Each is independent in $H$. Designate $(0,0),(2,0),(4,1)$ respectively. Between 0 and 2 the route through 1 agrees and the other route together with the supports fills the unbalanced cycle. Between 2 and 4 the route through 1 and 0 agrees and the other route again fills the cycle with the supports. Between 0 and 4 only their edge is induced. Unconditional avoidance on all balanced sets is impossible for any designation. The three positions must occupy distinct classes since opposite bits in one class cannot both be avoided. Among three classes two are nonadjacent, and the two induced paths between those have opposite parity. This example isolates the rule, without a first-failure claim.

## 3. A separation from all fixed bijections

Let $F_0$ be any connected nonbipartite triangle-free graph and let $\beta(F_0)$ denote the maximum number of vertices inducing a bipartite graph. Use labels one on $F_0$. The resulting graph is two copies of $F_0$ with a matching between corresponding vertices. Its independence number is exactly $\beta(F_0)$ by section 1.

Take any connected $K_4$-free graph $D$. Use one such comparison component per vertex of $D$, with no edges between components. In each pick a position $x_i$. Construct the original $G$ by adding $D$ on these positions. A triangle using an added edge lies entirely on designated positions since only one vertex per component has external neighbours. Thus $G$ is four-clique-free and all comparison edges stay bare.

Every balanced selection lifts while avoiding all designated positions, by one flip per affected component. In particular every extra forbidden set can designate one of those positions, and (1) holds. Conversely every safe set must be independent in the comparison graph. Hence
$$
                 |G|=2|D||F_0|,\qquad s(G)=|D|\beta(F_0).
$$
The comparison follows at every cap by the ordinary Ramsey theorem. One may take $F_0$ to be a triangle-free extremizer of order $M(t)$ and independence at most $t$, made edge-maximal, for any $t\ge2$. Maximality implies connectedness. A pentagon and $t-2$ edges give $M(t)>2t$, excluding bipartiteness. Thus the example also has order $2|D|M(t)$ and safe rank at most $2|D|t$. This does not assert equality at the first-failure order.

Now take $D$ to be a connected edge Folkman graph for triangles without a four-clique. Such graphs exist by the [edge Folkman construction](https://arxiv.org/abs/1207.3750), taking a component if necessary. Suppose some triangle-free graph of order $|G|$ has a fixed bijection carrying every independent set to a safe set. Identify labels by that bijection. Colour the edges of $D$ according to their presence in this graph. A triangle entirely present violates triangle-freeness, and one entirely absent is an independent triple sent to an original triangle. Both are impossible. This rules out **all** fixed bijections working on all independent sets. It does not rule out bijections tested only at one large size. Nor are these graphs first failures. Removing all the added edges leaves the same safe rank.

## 4. What remains when representatives are completely free

Fix the partition and $F$. Take all inclusion-minimal class sets $B$ of size at most $r$ admitting no safe system of distinct representatives in $G$. They depend on neither the labels nor a particular Ramsey selection. For a cycle write its edge vector over $\mathbb F_2$, and let $L$ be the span of **all** triangles of $F$, including those outside $B$.

There exist triangle-consistent labels for which every balanced set of size at most $r$ has safe representatives if and only if one can choose a cycle $z_B$ of $F[B]$ for every such $B$, with **no odd subcollection summing into $L$**. In particular a bad set whose entire cycle space lies in $L$ defeats this choice of $F$.

Indeed the labels must make every minimal bad set unbalanced, so choose a cycle on which their sum is one. Conversely the equations $p|_L=0$ (as a linear functional) and $p(z_B)=1$ are consistent exactly under the stated condition, by linear elimination. Any balanced set containing an insoluble subset would contain a minimal bad set, which is impossible. This describes a global obstruction even when each bad set individually has a usable cycle.

**Limit.** If $s(G)\le C$ then every $r$-set of classes is insoluble whenever there are that many classes. Merely listing these large sets and asking for a labelling recreates the Ramsey contradiction. The constructive content of section 2 is that it uses the original pairs and triples instead. We have no proof that they always permit a partition, class graph and compatible designations. The theorem does not claim that these designations are necessary for unrestricted decoding.

## 5. A failed global counting alternative

Choose $I$ uniformly from safe sets. For each $v$ condition on $I$ outside $N[v]$ and let $R_v$ be the natural logarithm of the ratio of completion counts with $v$ absent versus present. Both are positive on actual conditions, and $R_v\ge0$ by deletion. If $s(G)\le C$ and $n=M(C)+1$, convexity of $1/(1+\exp x)$ for $x\ge0$ gives
$$
 C/n\ge n^{-1}\sum_v\Pr(v\in I)\ge
        1/(1+\exp(n^{-1}\sum_v\mathbb E R_v)).
$$
Thus $\sum_v\mathbb E R_v\ge n\log((n-C)/C)$. In a triangle-free graph, with $k$ neighbours available after conditioning, $R_v=k\log 2$ and the expected number of occupied neighbours is at least $k/4$. The tempting universal bound
$$
        \sum_v\mathbb E R_v=O\left(\sum_v\mathbb E|I\cap N(v)|\right)       \tag{2}
$$
fails even after summing. Here are details, since a rare conditioning alone would not disprove (2).

**Nested graphs.** Let $D$ now be a large integer, $N=D^{12}$, $m=D^9$. Partition $N$ vertices into $D^3$ groups of size $m$. Use independent random edges of probability $D/m$ inside groups for $F$, and add independent cross edges of probability $D^2/N$ to obtain $L$. With probability tending to one the degrees in $F$ are between $D/2$ and $2D$, and degrees in $L$ at most $2D^2$, by binomial concentration. Also
$$
       \alpha(F)\le 5N\log D/D,\qquad \alpha(L)\le 17N\log D/D^2 .
$$
Indeed a $k$-set has at least $k(k/D^3-1)/2$ within-group pairs and at least $k(k-m)/2$ cross pairs. Multiply the corresponding nonedge probabilities by $(eN/k)^k$ at the ceilings of $4N\log D/D$ and $16N\log D/D^2$ respectively. Both products tend to zero. Expected triangle counts for one, two and three groups are respectively $O(D^6),O(D^5),O(D^6)$ by multiplying the three edge probabilities. Delete all vertices on triangles of $L$, at most $D^7$ with high probability, then remove $F$-isolates. There are at most $4D^7$ such isolates by counting edges to the deleted vertices. Fix a realization. Both graphs are now triangle-free, on $(1-o(1))N$ vertices, and the upper bounds persist.

**Independent set counts.** Write $i$ for their number including the empty set. The bound on $\alpha(L)$ gives $\log i(L)=O(N\log^2 D/D^2)$ by summing binomial coefficients. For $F$ we need $\log i(F)\ge cN\log^2 D/D$ for an absolute $c>0$. Weight independent sets by $\lambda^{|I|}$ with normalizer $Z(\lambda)$ and mean occupied fraction $p$. For $D^{-1/2}\le\lambda\le1$, conditioning outside a random closed neighbourhood leaves $k$ available neighbours. The centre probability is $\lambda/(\lambda+(1+\lambda)^k)\ge(\lambda/2)e^{-\lambda k}$ and the expected neighbour count is at least $k\lambda/4$. Thus $\mathbb E k\le 8Dp/\lambda$ by the maximum degree and $p\ge(\lambda/2)e^{-8Dp}$ by Jensen. This implies $p\ge\log D/(32D)$ for large $D$, by substitution of any smaller value. Integrate $d\log Z/d\log\lambda=|F|p$ over this interval, with $|F|$ denoting vertex count.

**Realizing the gap.** Use $L$ as the graph on the surviving vertices, called carriers. Add $2m$ tips per group adjacent to all its carriers and $h=\lfloor\epsilon N\log^2 D/D\rfloor$ hubs adjacent to every carrier. All new vertices together are independent. There is no four-clique and every edge is marked, since each carrier has an $F$-neighbour. The probability that some group has no selected tip is at most $D^3 2^m/(2^{2m}-1)$. Conditional on everything outside a group and its tips, there are at most $2^m$ choices with no tip, while clearing the carriers there permits every nonempty tip subset.

With all groups active, the relative counts with no hub and with at least one hub are exactly $i(F)$ and $(2^h-1)i(L)$, after cancelling tip choices. Choose $\epsilon$ sufficiently small compared with $c$. Hub occupancy is exponentially unlikely. For a given hub, when all groups are active and no other hub is occupied, its ratio is $i(F)/i(L)$. Thus the left side of (2) is at least of order $N^2\log^4 D/D^2$. On the typical event the total occupied-neighbour count equals the sum of degrees of selected vertices, at most
$$
                 2Nm+\alpha(F)(h+2m+2D^2)
                   =O(N^2\log^3 D/D^2).
$$
The exceptional probability times the crude $O(N^2)$ bound is negligible. The ratio diverges.

This disproves a universal unweighted charge. The example has huge independent tip sets, so it does not disprove a result restricted to first-failure order, a clipped charge, or an occupancy-weighted estimate. Even a constant-factor bound would not by itself give the exact Ramsey comparison.

## Verification

Run **python -B ramsey_decoding.py**. For small supplied instances, **port_certificate(v, f, p, g, r, single=None)** searches simultaneous designations for a given class graph and labelling. Supply a set of class labels, its edges, the subset labelled one, the original edges on (class, bit) positions, and the size limit. Edges are frozensets. None is reserved and cannot be a class label. An empty dictionary is a valid certificate. None means no designation passed for these inputs. **decode(x, f, p, certificate)** returns representatives of a balanced class set within the certified range. The search is exponential.

The checks include a four-cycle whose vector lies in the span of triangles through an external hub. They also include the three squares of the complete bipartite graph with parts of size two and three. Each square can be made unbalanced, as can any two together, but their sum is zero. These are tests of cycle algebra without an assertion of realizability as minimal bad sets. The marked example uses a triangle for the graph on ports and checks all 125 maximum projected selections. The separation from every fixed bijection uses the external Folkman result instead.

[Local checks](ramsey_decoding.py) compare the lift with direct independent sets, test conditional choices and verify the odd-relation criterion on small fixtures. They do not certify the universal claims, the asymptotic argument or the external existence theorem in Lean.
