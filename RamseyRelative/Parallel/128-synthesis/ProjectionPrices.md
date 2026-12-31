# Returning copies after paying for projection errors

[ShoreCopies](ShoreCopies.md) preserved **every** safe projection. Here some projections contain triangles. We pay for them using the rank slack of the repaired selection. The output uses the actual induced sample, including any triangles inside it. The criterion works for arbitrary orders and depths.

## 1. Data and construction

Let $G$ be an induced remainder of a four-clique-free graph of order $n$, after $k$ physical deletions. Conflict means a bare edge or a triangle, recomputed in $G$. Assume safe rank at most $C$. Fix $A\subseteq I\subseteq V(G)$, $|A|>k$. Use any nondecreasing lower price
$$
       C-|T|\ge p(q)\qquad(T\text{ safe in }G,\quad 0\le q\le |T\cap I|).
$$
The exact price is the minimum on the left under that condition, with empty minimum infinite. Earlier frozen prices survive induced deletion. Write $a=p(0)$ and let $r$ bound the **intrinsic** safe rank of $G[A]$. Only prices through $r$ will be needed.

For example, in [ConcentratedCopies](ConcentratedCopies.md) take the remainder after the prefix and further deletions, charging them all to $k$, and the surviving sample as $A$. If no $v$ sample points can accompany the prefix and every sample point individually can, then $r=v-1$ works whenever every sample edge with a prefix tip has no tip inside the sample. Indeed an intrinsically safe sample set then joins the prefix. In particular this works on a triangle-free sample. When $r<t$, the excess hypothesis of that note implies $p(q)\ge q$ for $q\le r$ with the exact price. A violation would give an excess of deficit at most $t-2$.

At each $u\in A$, in the link $L_u=G[N_G(u)]$ choose an independent set $K_u$ containing

* all isolates of the link, and
* every $v\in A$ such that $uv$ is bare **inside the sample**.

The required points are independent. Require also that $K_u$ avoid every sample neighbour on a sample triangle and have no link edge to any such neighbour. The minimum choice always works. Put $D_u=N_{L_u}(K_u)$, the open link neighbourhood. It is exterior to $A$, since sample neighbours either belong to $K_u$ or are protected by the last requirement.

Add a copy $u'$ of each sample point, joining it to all old neighbours except $D_u$. Between copies install exactly $G[A]$. There is no contact within a fibre. Projection is a graph homomorphism, hence the graph is four-clique-free, and all old bare edges remain bare. Every contact from $u'$ to $K_u$ is bare. Indeed old tips were excluded and a copy tip would have its original in $D_u\cap A$. Every intrinsically bare sample edge is therefore bare between copies too, since all common old tips are excluded and no sample tip exists.

## 2. The price of one failed output

For an old safe set $U$ and copy labels $J\subseteq A$ occurring together in a safe selection, put
$$
      j=|J|,\qquad b=|J\cap U|,\qquad F=U\cup J.
$$
Thus $j\le r$. Let $\mathcal E$ be the original conflicts inside $F$.

**Theorem.** If the output exceeds cap, some such $U,J$ have $a+1\le j\le r$, $|U|\ge C+1-j$. Every member of $\mathcal E$ is an actual triangle containing a singleton copy label $u\in J-U$ and an old exterior point $x\in U-A$ with $x\in D_u$. Every transversal $Z$ of these triangles obeys
$$
       \boxed{\quad b+|Z|\ \ge\ 1+p(j-|Z\cap J|).\quad}                 \tag{1}
$$
In particular if $p(q)\ge q$ throughout this range, with $m$ the maximum number of vertex-disjoint such triangles in this same selection,
$$
   b+3m\ge 1+p(\max(0,j-2m)),\qquad 5m\ge j-b+1.                     \tag{2}
$$
On a triangle-free sample replace $2m$ by $m$ and $5m$ by $4m$. There $m\le j-b$, so the number of singleton copies must itself be positive. The first price inequality in (2) needs no assumption $p(q)\ge q$.

**Proof.** The old part is safe, and the copy part is intrinsically safe on the sample by construction. A bare edge of $G$ cannot occur in $F$ since all original link isolates are kept and projection cannot create a support for such an edge. Represent each point of $F$ by its old vertex when possible, otherwise by its selected copy. Each projected triangle lost at least one contact, necessarily of the stated form. For a triangle-free sample all contacts between a copy and another sample label are bare whenever present, so a lost triangle has exactly one sample point and two exterior points.

Now $F-Z$ is safe, has at least $C+1-b-|Z|$ points and retains at least $j-|Z\cap J|$ pool points. This proves (1). The vertices of a maximal disjoint family cover every triangle, costing three per triangle with at most two labels from $J$, or one in the triangle-free case. Substitution proves (2), including when $j-2m<0$ by monotonicity. Each disjoint triangle needs its own singleton label.

Thus it suffices to make these inequalities impossible for every candidate selection. This gives a strict order gain of $|A|-k$ at cap $C$. At maximum order each permissible installation must instead supply the whole packing in **one** excess. For instance if $p(q)\ge q+\lambda$ for $0\le q\le r$, the triangle-free bound becomes $4m\ge j-b+1+\lambda$, hence $3m\ge1+\lambda$. More generally use (1) directly for nonlinear common prices.

## 3. Choosing contacts by the depth of old witnesses

For a triangle-free sample, take $K_u$ maximal independent in $L_u$ subject to the required inclusions. Then $D_u$ is its complement in the link and all new edges are bare. The following sufficient test does not need pointwise projection.

For each $u$ form a graph of exterior link edges $xy$ that occur together in some old safe $U$ of size at least $C+1-r$ avoiding $u$ and all required points of $K_u$. Ask for an independent $K_u$ containing the required points and meeting every such edge. This is a Boolean problem with negative clauses on all link edges and positive clauses on the listed ones. Extend any solution to maximality. An excess would have no lost triangle, contradicting (1) when $p(q)\ge q$. The tests at different centres are independent sufficient tests. Failure need not occur in the same old selection, which is why (1) is stronger.

Even if some tests fail, one can allow an exceptional set of centres and exterior vertices meeting every missed listed triple $\{u,x,y\}$. For example with the uniform extra price $\lambda$ above, fewer than $(1+\lambda)/3$ such vertices suffice by the disjoint packing bound. These vertices need not be physically deleted.

## 4. A simultaneous counting test

Still assume $G[A]$ triangle-free. For each centre $u$, let $H_u$ be its required points and let $W_u$ be the link vertices outside the closed link neighbourhood of $H_u$. Choose independently at each centre a random maximal independent extension of $H_u$. The distributions may differ. All new edges are bare, because every link vertex outside the chosen row has a chosen neighbour and is therefore omitted.

For each old safe $U$ of deficit $d=C-|U|<r$, take every independent $J\subseteq A$ of size $d+1$ with $H_u\cap U=\varnothing$ for $u\in J$. Record only
$$
                (J,(U\cap W_u)_{u\in J}).
$$
Discard duplicate records. One can also retain only coordinatewise minimal records at fixed $J$. Writing $\rho_u(B)=\Pr(K_u\cap B=\varnothing)$, a sufficient condition for gain is
$$
             \sum_{\text{retained records }(J,(B_u))}\ \prod_{u\in J}\rho_u(B_u)<1.     \tag{3}
$$
Indeed the bad event for a record is exactly that all the specified copies can accompany its old witness. Every excess includes such a choice of $d+1$ copies. Shrinking the recorded sets enlarges the event. The product is exact even with shared exterior vertices since the random choices belong to centres. The union bound proves (3).

For an explicit version choose a uniform random ordering on each $W_u$, greedily accepting available vertices. Each $x\in B_u$ is accepted if first in its closed neighbourhood in $L_u[W_u]$. For any $D\subseteq B_u$ with disjoint such neighbourhoods these events are independent by uniform relative order. Put
$$
       c_u(B_u)=\max_D\sum_{x\in D}\frac{1}{1+\deg_{L_u[W_u]}(x)}.
$$
Then $\rho_u(B_u)\le\exp(-c_u(B_u))$. At maximum order, if every retained record has total $c$ at least $z$, there must be at least $\exp(z)$ distinct retained records. These can have different $J$.

There is a useful link to (2). Suppose $p(q)\ge q+\lambda$ through $r$, $\lambda\ge0$, and every $L_u[W_u]$ has maximum degree at most $D_0$. For **any** record, form $U\cup J$ before randomization. The triangle-free proof of (2) applies already, since all required contacts are avoided and $J$ is independent. Thus there are at least $(1+\lambda)/3$ disjoint lost triangles. In each $uxy$ with $u\in J-U$, either an exterior end lies in $W_u$ or **both** are adjacent in the link to required sample neighbours. In the latter case one has a length-three link path from one sample neighbour through $x,y$ to a different sample neighbour (the link is triangle-free and isolates have no neighbours). If no such paths exist, (3) forces at least
$$
             \exp\!\left(\frac{1+\lambda}{3(1+D_0)}\right)
$$
distinct records. More generally subtract any upper bound on the number of disjoint triangles of the latter kind from $(1+\lambda)/3$ before dividing by $1+D_0$. This separates contacts no extension can use from those that cost probability. Large degrees or many such paths can make this estimate vacuous.

## 5. Two failed installations and a successful one on the same sample

Take $s\ge2$ disjoint identical modules. Use the following construction in each.

1. Start with sample edge $uv$ with tips $x_1,x_2$.
2. At centre $u$ add two wheels on rims $(v,x_i,y_i,z_i,w_i)$, $i=1,2$. At centre $v$ add a wheel on $(u,x_1,y_3,z_3,w_3)$. Each rim is a five-cycle, all its vertices adjacent to its centre. Only the indicated vertices are shared.
3. Add a private leaf at each $z_i,w_i$ and one at $v$. There are no other edges.

The graph is four-clique-free by gluing along triangles. Use all endpoints as $I=A$, $k=0$, $C=12s+s-1$, $r=s$. Each selected $z_i,w_i$ can be replaced by its leaf for calculating old rank. The baseline takes the seven leaves, both $x_i$ and all three $y_i$. Taking $u$ needs one omission from each of $\{x_i,y_i\}$, taking $v$ needs its leaf omitted and one omission from $\{x_1,y_3\}$. Taking both requires omitting both $x_i$ and the leaf at $v$, which suffices. Thus the module maxima with exactly zero, one or two sample labels are $12,11,11$. The exact price through $2s$ is
$$
                   p(q)=s-1+\lceil q/2\rceil .
$$
It is at least $q$ through $2s-1$. Ordinary doubling really does exceed the cap, using both labels twice in every module for $13s$ points. Every sequential pointwise prescription from ShoreCopies has the same problem since each relevant component contains a five-cycle and full copying preserves the supports.

The minimum $K_u,K_v$ in Section 1 also fail. Take the baseline together with $u'$ in every module. It still meets $y_1,y_2$ by supported contacts with tips $z_1,z_2$ and misses both $x_i$. This gives $13s$ again, now entirely through singleton copies. The projected triangles $ux_i y_i$ force one disjoint error per module. Here (2) already requires linearly many in any excess since $p(q)-q\ge\lceil s/2\rceil-1$ through $r$.

Finally enlarge $K_u$ by $y_1,y_2$ and $K_v$ by $y_3$. Both are maximal independent. A selection using $u'$ loses both $y_1,y_2$ and one using $v'$ loses the leaf at $v$ and $y_3$. At most one copy occurs. With any old endpoint the old part has at most eleven points, and with neither endpoint each of those losses comes out of the baseline (each rim vertex paired with a leaf still contributes at most one). Hence the new rank is exactly $12s$. The cap is preserved while some small projections remain unsafe, for example $u',z_1,w_1$.

In fact (3) proves recovery without prescribing the successful choices. Only old maxima have deficit below $r$, so $J$ needs one point in each module. Every maximum avoids both endpoints in each module, takes the leaf at $v$ and takes both $y_1,y_2$. This forces the label $u$ everywhere. Its available graph consists of the two edges $y_i z_i$ for $i=1,2$. The baseline realizes the unique minimal record with just $y_1,y_2$ per module. Greedy extension misses it with probability $4^{-s}$. The bound is exact since that record alone witnesses failure.

This is a control for the rank calculation, below first-failure order. [Checks](projection_prices.py) compute the module profiles directly and test the packing inequalities. The open step is to force a suitable sample and an installation whose projected errors are affordable in a maximum-order graph. No numerical endpoint or formal proof is claimed.
