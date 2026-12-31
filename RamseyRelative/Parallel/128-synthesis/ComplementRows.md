# Complementary rows and the factor two

[Maximal link traces](MaximalLinkTraces.md) left an ordered matching alternative for unrestricted triangle links. Here it disappears throughout a range of recovery prices. Section 5 also strengthens the remaining matching obstruction to induced matchings of arbitrary fixed sequence length. The key is to let adjacent sites use **different depths** in a common triangle-free template. Complementary subsets pay for the large rows.

**Theorem.** Let $H$ be four-clique-free with safe rank at most $c$. A safe set contains no bare edge and no triangle. Let $x$ have deficit $d=c-\max_{S\ni x}|S|$ over safe selections. For each fixed $0<\epsilon<1$ and all sufficiently large $d$, one of the following holds.

* We can add at least $(2-\epsilon)d$ vertices to $H$ at cap $c$.
* There are $\exp(\Omega_\epsilon(d))$ inclusion-maximal safe selections of deficit below $d$, pairwise separated by $\Omega_\epsilon(d)$ in symmetric difference on $N_H(x)$.

No degree, chromatic or matching hypothesis on the link is needed. In fact in the second alternative the deficit cutoff can be taken to be $(1-\eta)d$ for some $\eta(\epsilon)>0$.

In a maximum-order first failure take $H=G-Y$, $c=C$, $E=|Y|$. If $c=s(H)<C$ is used instead take $E=M(c)-|H|$ by smaller-cap comparison. In either case an order gain above $E$ is impossible. Therefore $E\le(2-\epsilon)d$ forces the second alternative (apply the theorem with $\epsilon/2$). This includes **every further prescribed deletion** $Z$ avoiding $x$ for which $E+|Z|\le(2-\epsilon)d$, keeping the same cap. Intrinsic deficit cannot decrease under induced deletion. Selection maximality refers to the remainder actually used.

## 1. Sampling an arbitrary link

Write $N=N_H(x)$. For a maximal safe $T$ of deficit $j=c-|T|<d$, its blockers at $x$ are the selected bare neighbour singletons and the pairs forming triangles at $x$ in $T$. Their transversal number is at least $d-j+1$, since deleting a transversal permits insertion of the absent $x$.

For any system of singletons and pairs of transversal number $a$, retaining each point independently with probability $q$ and keeping only **whole** constraints gives
$$
                \mathbb E\,\tau(\mathcal B[R_q])\ge q^2 a.             \tag{1}
$$
Here are the details. In every induced system of rank $b$ (minimum transversal size), at most $2b$ vertices can lower the rank on removal. Such vertices are exactly the union of the minimum transversals. For the complementary maximum independent sets of size $\alpha$ the sizes of their union and intersection sum to at least $2\alpha$. Indeed on adding a new maximum $I$ to a nonempty family of union $U$ and intersection $A$, $A\cup(I\cap U)$ is independent. Each point of $I\cap U$ occurs with all of $A$ in some earlier member, which suffices for constraints of size at most two. Thus $|A-I|\le|I-U|$. Induct from one member and take complements.

For $f(q)=\mathbb E\tau(\mathcal B[R_q])$, differentiating the finite multilinear expectation in each coordinate gives $q f'(q)$ equal to the expected number of retained vertices whose removal lowers the rank. Each drop is exactly one. Hence $q f'(q)\le2f(q)$ and $f(q)/q^2$ is nonincreasing for $q>0$. This proves (1). Disjoint pairs give equality.

We may restrict any representative $T$ to a system of transversal number exactly $d-j$ on at most $2(d-j)$ points. First remove vertices until that rank is reached, then take an inclusion-minimal induced system of that rank. Every point is now essential, so the preceding bound applies. The sampled rank changes by at most one per point. Therefore for every $\rho>0$,
$$
 \Pr\{\tau(\mathcal B[R_q])<(d-j)q^2-\rho d\}\le \exp(-\rho^2 d).      \tag{2}
$$
Indeed expose the at most $2d$ indicators. Each conditional expectation increment has range of length at most one and exponential moment at most $\exp(\lambda^2/8)$ by the tilted variance argument in [the preceding note](MaximalLinkTraces.md#1-finite-recovery-from-a-bounded-degree-subgraph). Multiply and optimize. Additional constraints can only help.

## 2. One assignment at every width

Fix an integer $n\ge3$ and $0<\eta<1$. Give each point of $N$ an independent uniform symbol in $[n]$. For every nonempty proper $A\subset[n]$ use the row $J_A$ of points with symbol in $A$, with width $q_A=|A|/n$ and threshold
$$
                       t_A=\lfloor(1-\eta)dq_A^2\rfloor .
$$
For $\rho=\eta/(4n^2)$ take a maximum-cardinality family of maximal safe selections of deficit below $(1-\eta)d$ separated on $N$ by more than $\rho d$. Write $K$ for its size. If
$$
                       2^n K\exp(-\rho^2 d)<1,                        \tag{3}
$$
some symbol assignment makes **every** row successful at its threshold. Success means no safe selection of deficit below $t_A$ can accompany one site on that row.

Apply (2) to all representatives and labels simultaneously. For any relevant maximal $T$ use a nearby representative of deficit $j'$. There is a subtlety here: nearness on the link need not control the difference of the deficits. Choose the representatives **greedily in order of nondecreasing deficit**, retaining a selection exactly when it is far from all earlier representatives. Then the nearby representative has $j'\le j=c-|T|$. The greedy list has size at most the maximum packing size $K$ in (3). Losing at most $\rho d$ points from the link decreases sampled rank by at most $\rho d$. Thus
$$
           j+\tau(\mathcal B_T[J_A])\ge dq_A^2-2\rho d\ge t_A.
$$
A safe selection $S$ of deficit below $t_A$ extends to such a $T$ by fewer than $t_A-j$ additions, so some blocker remains intact in $S$ on the row. A bare neighbour is isolated in that row and a pair gives a triangle. This argument includes an empty representative list, in which case no such $S$ exists.

Use a simple triangle-free template $Q$ labelled by these subsets, edges only between disjoint labels. Require
$$
               \alpha(Q[\,|A|\le k\,])\le \lfloor(1-\eta)d(k/n)^2\rfloor
                         \qquad(1\le k<n).                            \tag{4}
$$
Attach each site to its row. A neighbourhood of $x$ is triangle-free and has no originally bare internal edge. Adjacent sites have disjoint rows, so template edges stay bare, site contacts gain no tip from another site, and no four-clique appears. The old selection is intrinsically safe in $H$. Its deficit pays the largest threshold used, while (4) bounds the number of selected sites by that threshold. This proves the cap bound with all actual witnesses in the same output.

## 3. The complementary construction

For $1\le k<n$ distribute total mass
$$
             w_k=w_{n-k}=\frac{2s-1}{ns},\qquad s=\min(k,n-k)
$$
uniformly among the $k$-subsets. Every pairwise intersecting family on levels through $k$ has mass at most $(k/n)^2$.

For $i\le n/2$ an intersecting family of $i$-sets has fraction at most $i/n$. To see this, in a cyclic ordering with a chosen interval starting at zero, all other intersecting length-$i$ intervals start at offsets $1,\ldots,i-1$ or $1-i,\ldots,-1$. Starts $a,a-i$ for $1\le a<i$ give disjoint intervals. Thus at most $i$ intervals occur. Average over cyclic orderings. Up to the middle level the contribution at $i$ is at most $(2i-1)/n^2$, proving the prefix bound by summation.

For $k>n/2$ pair each included upper level $i$ with $n-i$. Complementary sets cannot both occur, so their two levels together cost at most $w_{n-i}$ by equal masses. Relative to the earlier lower-level allowance this adds at most
$$
      (i/n)w_{n-i}=(2i-i/(n-i))/n^2\le(2i-1)/n^2 .
$$
Every lower level is paired at most once. This proves all prefix bounds simultaneously. Total mass $W_n=\sum_{k=1}^{n-1}w_k$ tends to two, since the loss from $2(n-1)/n$ is at most $2(1+\log n)/n$.

**Realization.** Fix $n,\eta$ and $0<\xi<1-\eta$. Make $\lfloor(1-\eta-\xi)d\,w_k/\binom nk\rfloor$ sites of each type of size $k$. For every permitted pair of sites independently take its edge with probability $d^{-3/4}$. Put $\delta=\xi/(2^n n^2)$. With probability tending to one no independent selection uses at least $\delta d$ sites from each of two disjoint types. Indeed a fixed such selection survives with probability at most $\exp(-\delta^2 d^{5/4})$ and there are at most $2^{2d}$ candidates. Its heavy types must therefore intersect pairwise. Within any prefix the heavy sites number at most $(1-\eta-\xi)d(k/n)^2$ and the others number at most $2^n\delta d$. This gives (4), including the floors by integrality. Expected triangles are $O(d^{3/4})$, so in a common outcome deleting one vertex per triangle loses $o(d)$ sites, for example at most $d^{7/8}$ for all sufficiently large $d$. Neither the prefix bounds nor the label rule can fail upon deletion.

The surviving order is at least $(1-\eta-\xi)dW_n-o(d)$. Choose $n$ large and then $\eta,\xi$ small in terms of $\epsilon$. Failure of (3) gives the required exponentially many separated maximal selections, and success gives the promised gain.

## 4. Why two is the exact limiting coefficient for this test

Allow arbitrary measurable labels in a probability space with widths $q_v$, disjoint up to null sets across edges, and require $\alpha(Q[q_v\le q])\le dq^2$ for every $q\in[0,1]$. For a random symbol the sites seeing it are independent. Hence $F(q)=\sum_{q_v\le q}q_v\le dq^2$. No site has width zero. Consequently
$$
     |Q|=F(1)+\int_0^1 F(q)q^{-2}\,dq\le 2d.
$$
Each site contributes $q_v+q_v(1/q_v-1)=1$. Together with Section 3 this is sharp asymptotically. It bounds the quadratic prefix certificate only. Pairing contacts before sampling, using bare blockers or exploiting actual trace compatibility may do better.

[Checks](complement_rows.py) test the sampling polynomial, the weighted prefix inequalities and an actual mixed-width installation. The example uses ten triangles sharing a centre of deficit nine. Eleven sites with three different widths preserve the cap of twenty. The full-width sites in this finite test are permitted by the prefix argument although unnecessary in the limiting construction.

## 5. Beyond the factor two: induced matchings

For any fixed $A>0$ and positive integer $l$, suppose $E\le Ad$. For sufficiently large $d$ either there are $\exp(\Omega_{A,l}(d))$ maximal selections of deficit below $d/2$ separated by $\Omega_{A,l}(d)$ on $N$, or the link contains $l$ ordered **induced** matchings, each of size $\Omega_{A,l}(d)$. Each lies in a single such maximal selection. The endpoints of a later matching contain no earlier matching edge. Here induced means induced in the full original link of $H$, even including its unused edges. The constants depend on $l$, so this complements the [growing-length ordinary matching result](MaximalLinkTraces.md) rather than upgrading all its parameters at once.

**Two ways to pay a selection.** Set $D=l$, $r=\lfloor d/32\rfloor$. Fix a subgraph $F$ of the link of maximum degree at most $D$. Choose a large constant power of two $P=P(A,D)$ as specified below. For each dyadic $2\le p\le P$ test each relevant maximal $T$ for either of these certificates.

1. There are $r$ disjoint blockers in $T$ using bare singletons and edges of $F$.
2. The full link on $N\cap T$ has a subgraph with $rp$ edges and maximum degree at most $p$.

If all tests pass, the first alternative follows. To prove this assign independent fair coins to the contacts. In the first mode use the [priority matching rule](MaximalLinkTraces.md#1-finite-recovery-from-a-bounded-degree-subgraph) on all of $F$ with uniform colours in $[p]$, but give a kept edge its colour on both ends only if both are in the first mode. Give first-mode bare contacts independent uniform colours. In the second mode colour each contact independently and uniformly. Ignore unassigned contacts.

For certificate 1 the expected number of listed blockers wholly paid in a particular colour by the first mode is at least $r/(8Dp)$. At most $5rD$ independent variables matter, including the mode coins. Each change affects at most two counts in the list. As in (2), falling below $r/(16Dp)$ has probability $\exp(-\Omega_{D,P}(d))$ or less.

For certificate 2 use the vertices of the displayed subgraph falling in the second mode with the specified colour. The expected cover number of its induced edges is at least the expected number of isolated edges there. Each edge is isolated with probability at least
$$
        (2p)^{-2}(1-1/(2p))^{2p-2}\ge 1/(16p^2).
$$
Thus the mean is at least $r/(16p)$. The cover number changes by at most one per vertex indicator on at most $2rp$ vertices, so falling below $r/(32p)$ again has probability at most $\exp(-\Omega_{D,P}(d))$. Isolation is used only inside the sampled certificate to lower-bound its cover number. Further edges in a row cannot destroy any pair blocker.

Set $u_p=\lfloor r/(128Dp)\rfloor$. Use maximal representatives separated by more than $u_P$ on $N$. Unless there are exponentially many, the union bound gives each representative cover number at least $2u_p$ per colour simultaneously for a chosen $p$. As before, losing $u_P$ points to the representative difference and fewer than $u_p$ to extension leaves a whole blocker. Install anticomplete levels at these thresholds with independence budgets $u_p-u_{2p}$, using zero for $u_{2P}$. Each fixed $p$ supplies $(p-o(1))(u_p-u_{2p})$ sites by the [fixed-target formula](RowHomomorphisms.md#2-fractional-rate-and-finite-tests) for a complete target. Each term is at least $r/(1024D)$ for large $d$. Thus a constant number of dyadic steps depending only on $A,D$ suffices to beat $E$. This fixes $P$ before the concentration argument.

**Extracting a matching.** If the separated alternative fails, start with $F$ empty and then take the union of earlier extracted matchings. At each of $l$ steps some $p,T$ fail both tests. Remove fewer than $2r$ points covering the first system, by the endpoints of a maximal disjoint list. In the full remaining link on the trace take a maximal subgraph of degree at most $p$. It has fewer than $rp$ edges, so fewer than $2r$ vertices of degree $p$. Remove these saturated vertices. Every remaining edge belongs to the subgraph, by maximality. We have maximum degree below $p$, no remaining bare blockers or earlier matching edges, and cover number greater than $d/2-4r$ by the original insertion bound. Take a maximal induced matching. The closed neighbourhoods of its endpoints cover every edge, or else another edge could be added. Each matched pair pays at most $2p$ cover points. Thus there are more than $(d/2-4r)/(2P)$ matched edges, as required.

This leaves the unrestricted comparison open. Neither argument forces existence of the large deficit, or turns maximal selections into maxima. In particular, bills above twice the deficit may still require confronting induced matchings.
