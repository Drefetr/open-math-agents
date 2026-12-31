# Ramsey prices for eligible pools and whole exteriors

The proposed competitor screen is valid. Smaller-cap comparison and ordinary copies already imply a stronger bound on every eligible pool. A different use of Ramsey order gives a square-root stopping scale up to logarithms for [PackedPrices](PackedPrices.md) when the pool includes **all** surviving entrants.

## 1. The competitor screen and its scope

Use one graph of maximum order $n=L(C)$ at the least failing cap. Write $M(d)=R(3,d+1)-1$, $M(0)=0$. After $k$ deletions let $H$ be the induced remainder, with bare edges and triangles recomputed there. A safe set contains neither. Put $m=k+1$. For $A$ of size at least $m$, let $r$ be the intrinsic safe rank of $H[A]$. Assume a nondecreasing integral price
$$
 C-|U|\ge p(q)\quad(U\text{ safe in }H, 0\le q\le |U\cap A|),
 \qquad p(q)\ge q\quad(0\le q\le r).
$$

In [TipAssignment](TipAssignment.md) put $\ell=\min_j h_j$ over $p(0)<j\le\min(r,m)$. An empty range already gives recovery by that theorem. The competitor graph is triangle-free because every edge is bare in the pool. If it has an independent set of size $m-\ell+1$, complete it to an $m$-sample. Its matching number is at most $\ell-1$, impossible. Thus $|A|\le M(m-\ell)$.

**Stronger bound.** Intrinsic safe sets in the pool remain safe in $H$. Applying the price to a largest one gives $r+p(r)\le C$, hence $r\le C/2$ and $|A|\le M(r)$ by smaller-cap comparison. Moreover
$$
 \boxed{ \quad r\le k-\max_{0\le d\le r}\{M(d)-d:
            p(q)\ge q+d\text{ for all }0\le q\le r-d\}.\quad}       \tag{1}
$$
Indeed double any $r-d$ distinct pool points by independent twins, keeping complete adjacency over old edges. This preserves four-clique-freeness and safe projection since old bare pairs have no tip even between fibres. A safe output with $q$ repeated labels has projected deficit at least $q+d$. Adjoin a disjoint triangle-free extremizer of cap $d$. Maximum order gives (1).

In particular $r\le k$. Now $d=\ell-1$ qualifies. If $p(q)<q+d$ for some $q\le r-d$, then $j=q+d$ is in range and $h_j\le j-q=d$, impossible. Since $M(d)\ge2d$ by disjoint edges, (1) implies $r\le m-\ell$ and credits the full surplus $M(d)-2d$ beyond the matching screen. Thus **every eligible pool already lies below the proposed ceiling** in a least failure. Large pools can escape by failing eligibility. In particular a price through $r_0-1$ from PackedPrices does not give eligibility through the intrinsic rank of an arbitrary larger pool.

## 2. Ramsey recovery from omitted mass

The following argument uses maximum order alone. For the same remainder $H$ put $a_0=C-s(H)$, where $s$ denotes safe rank. Set
$$
 W=\max\left\{\sum_x w_x:0\le w_x\le1,\quad
                  \sum_{x\notin U} w_x\le C-|U| \text{for every safe }U\right\}.
$$
Write $b=\lfloor\max(0,W-a_0)/18\rfloor$. Then
$$
            M(a_0)\le k,\qquad M(b)-b\le k.                        \tag{2}
$$
Thus $W=O(\sqrt{k\log(k+2)})$ for $k\ge1$ by the [Ramsey lower bound](https://arxiv.org/abs/1302.6279). For $k=0$ a leaf at any positive-weight point would pay by integrality, so $W=0$.

**Proof.** Disjoint union gives the first inequality. Take optimal weights and one maximum safe $T$. It carries mass $P\ge W-a_0$. In $H[T]$ start with the weights as capacities. Repeatedly load an edge with the smaller of its two positive residual capacities and subtract that amount at both ends. Orient it from an endpoint exhausted at that step. Outdegree is at most one. At termination the positive residual vertices are independent. Write $F$ for total edge load and $R$ for residual mass, so $P=2F+R$.

If $R\ge P/9$, pack positive residual vertices greedily into disjoint groups reaching one unit of residual mass each. Each finished group weighs less than two, the unfinished part less than one, so there are at least $\lfloor R/2\rfloor\ge b$ groups. Their union is independent.

Otherwise $F>4P/9$. Give each vertex one of two roles independently with equal probabilities. Some assignment keeps at least $F/4$ load on edges directed from the first role to the second. These form disjoint stars since each first-role vertex chose at most one edge. Each star has load at most one by its centre capacity. Group whole stars greedily as above. At least $\lfloor F/8\rfloor\ge b$ disjoint groups each carry one or more units of internal edge load.

Use $b$ groups from the successful branch. As in [ReturnSlots](ReturnSlots.md), reserve $b$ independent labels in a triangle-free graph of order $M(b)$ and independence number $b$ (a smaller independence number permits one more isolated point). Install the remaining vertices as sites with their induced edges. A site sees exactly the groups of its neighbouring labels. Each row is safe as a subset of $T$. It contains no triangle and gives no old bare edge a tip. Adjacent sites see disjoint rows, so the output is four-clique-free with bare site edges.

A safe selection uses an independent site set $J$ and a safe old part $U$. If $J$ sees $d$ labels, extending it by all unseen labels gives $|J|\le d$. In the independent branch each seen group is wholly omitted because contacts are bare. In the star branch every loaded edge in a seen group loses an endpoint because a selected site sees both ends. Incident loads are bounded by vertex weights. Thus $|J|\le d\le w(V(H)-U)\le C-|U|$, proving (2).

In particular, in the weighted construction of TipAssignment the residual weights $w_x-c_x$ on the exterior, zero elsewhere, qualify here. Every selected old label charges at least one unit to missing points, leaving at most the actual deficit for residual charges. Consequently that method cannot even supply linearly many unit groups for unbounded bills in an order maximizer.

## 3. A short exchange outside any prescribed base

Fix **any** $B$ of size at most $C$, possibly with points already deleted. For an integer $1\le D\le C$, suppose every safe $U$ of $H$ satisfies
$$
                 t=C-|U|\ge\min(D,|U-B|).                           \tag{3}
$$
Then
$$
                         D\le 4(W+a_0).                             \tag{4}
$$
Indeed if $a_0\ge D/4$ this holds. Otherwise a largest $U$ has at most $a_0$ points outside $B$, hence $|B\cap V(H)|\ge C-2a_0>C/2$. Put weight $\min(1/2,D/C)$ on every surviving base point. At $t\ge D$ the entire mass is affordable. At $t<D$ the omitted base count is at most $t+|U-B|\le2t$. Thus the weights qualify and give $W\ge D/4$.

In particular take $D_*=\lfloor4(W+a_0)\rfloor+1$. If $D_*\le C$, some actual safe $U$ has
$$
                      C-|U|<D_*,\qquad |U-B|>C-|U|.                 \tag{5}
$$
One may replace $W,a_0$ by upper bounds from (2). This holds afresh after every common deletion, with the actual total bill. It does not require independent choices of witnesses for different base points.

## 4. Consequences for the two scales

Use [PackedPrices, Section 1](PackedPrices.md#1-finite-alternative) with its notation $X,F,B,R,Z,a,f$ and take $I=R-B$, $b_{old}=C$ in its transversal argument. Use $r_0$ for its stopping scale and $p_0$ for its transversal increment. Suppose its size hypothesis holds. The actual remainder here is $H=G[R-Z]$ with bill $K=n-|R-Z|$. Every intrinsically safe $U$ there can accompany $X$ in the earlier graph, with fresh deficit exactly $C-|U|$. The common price therefore gives
$$
 C-|U|\ge \left\lceil f(\min(r_0-1,|U-B|))\right\rceil .
$$
Consequently (3) holds with $D=r_0-1$ when positive. In fact it holds with $D=\min(C,\lceil f(r_0-1)\rceil)$ by monotonicity. Hence
$$
 \boxed{\quad r_0=O(1+\sqrt{K\log(K+2)}),\qquad
 K\le n-|R|+\lfloor\log_2 C\rfloor p_0.\quad}                       \tag{6}
$$
The robust witnesses of PackedPrices have $s<2r_0$ and depth below $f(s)\le 3s/2$. This simultaneously bounds their depth and distinguished counts. They are witnesses in the earlier frozen graph. Separately (5) produces intrinsic witnesses in the cleared remainder at comparable upper scale, even after another $p_0$ deletions with bill adjusted. The two witnesses need not coincide.

In the regime of [ConditionalDepth](ConditionalDepth.md), $g=\log C/\log\log C$ and $n-|R|\le Cg^A$. Taking $p_0=\lceil Cg^B\rceil$ for any fixed positive exponent $B$ (here distinct from the base set), the full exterior has enough points since $n>M(C)$ and the excluded base costs at most $C$. Formula (6) gives $r_0\le C^{1/2+o(1)}$. Also $a\le a_0$ on clearing the seed neighbourhood even before $Z$, so (2) alone bounds that minimum by $O(\sqrt{Cg^A\log C})$. The new conclusion concerns robust exchanges beyond the minimum. It does not put the exponentially separated list of ConditionalDepth at this smaller depth.

There is a precise restriction on localization. If the priced pool omits a region $E$ outside the base, the same argument works after deleting $E$, adding $|E|$ to $K$. Alternatively it suffices that every safe selection of deficit below $D$ uses at most $z$ points of $E$. Then at those depths the omitted base count is at most $2t+z$. In particular the original estimate applies unchanged if $z=0$. A positive-density pool alone gives no such guarantee.

Thus the whole-exterior obstruction must occur early. The remaining issue is to convert the many cheap exchanges into an order gain, or control entrants outside a prescribed region well enough to localize (6). The results are symbolic paper proofs. See [checks](pool_order.py).
