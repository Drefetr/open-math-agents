# Two scales of local sparsity in one residual graph

The previous [residual graph](ResidualGraph.md) controlled only those edges of a small set with few common neighbours there. We can now bound **all** edges of every small set simultaneously. The construction and the sampling proof use opposite orders. Each sampling stage starts a new list of selected classes but carries over the actual weights, including their correlations.

## 1. Statement

Let $G$ be $K_4$-free of safe rank $C$ and order $n\ge M(C)$. Original bare edges and triangles are forbidden. Fix $0<\eta,\alpha<1$ and $A\ge1$. Use natural logarithms and put
$$
 l=\log C,\quad t=\log l,\quad g=l/t,\quad h=t/\log t,\quad b=C^{1-\alpha}.
$$
Write $d_S(xy)=|S\cap N_G(x)\cap N_G(y)|$. For sufficiently large $C$ there is a single spanning $R\subseteq G$ and constants $K,\beta>0$ depending only on the fixed parameters such that
$$
\begin{aligned}
 e(R[S]) &\le K |S| C/h && (|S|\le C t^A),\\
 |\{xy\in E(R[S]):d_S(xy)\le b\}| &\le K |S| C/g && (|S|\le C l^A),\\
 d_{V(G)}(xy)&\le KC/g && (xy\in E(R)).
\end{aligned} \tag{1}
$$
For every $W$ of order at least $\eta n$, even after any deletion of at most $\beta nC$ edges of $R[W]$, there is a subgraph $J$ with at least $\beta nC$ edges and minimum degree at least $\beta C$ on its vertex set, of one of these types.

* Every edge is originally bare.
* Every edge has at least $b$ common neighbours **in $J$**.

Thus either type has small-set expansion. For every nonempty $S\subseteq V(J)$ of size at most $Ct^A/h$,
$$
 |S\cup N_J(S)|\ge \min(1,\beta/(2K))h|S|. \tag{2}
$$
Indeed if the closed neighbourhood has order at most $Ct^A$, it spans at least $\beta C|S|/2$ edges, so apply the first bound. Otherwise use the size restriction on $S$. In the bare case the same argument replaces $(t,h)$ by $(l,g)$ using the second bound. The estimates concern a subgraph, with no claim about its intrinsic safe rank.

## 2. A finite composition rule

On $X$ of size $N$ start with weights one. In stage $i$ take sets of size at most $r_i$ with at most $k_i$ memberships per vertex of $X$. Designate edges on their intersections with $X$ with at most $b_i$ common neighbours within the corresponding set in $G$. Denote the union of that stage's lists by $P_i$. The stages and lists are fixed before sampling. Choose integer $s_i\ge1$, $k_i\ge1$, $H_0=1$ and ceilings $H_i$ with
$$
 L_i=s_i+1+\lceil 2k_i\log H_i\rceil,\qquad
 H_{i-1} e(2k_iL_i)^{k_i}\le H_i . \tag{3}
$$
Here $e$ as a constant is Euler's number.

For stage $i$ reset the class history, **not the weights**. Use the [residual sampling step](ResidualGraph.md#2-sampling-sets-containing-triangles) with this modification. On $V=S\cap X$, remove intersections with earlier selected classes of this stage that contain more than $1/(2k_i)$ of remaining positive mass, but stop also as soon as remaining mass is at most $|V|$. Call the mass then $Z$. Using only designated edges, remove remaining neighbourhoods of pivots in $V$ while their mass exceeds $Z/s_i$. Keep the remainder with probability $q_i=1-1/(2k_i)$, otherwise one uniform removed class, keeping nothing on this latter event if none exists. Append a selected class to the stage history. Divide retained weights by their retention probabilities, zero other weights in $V$, and leave the exterior alone.

The first removals start from at most $H_i|V|$ and reduce the mass geometrically down to the new stopping level. Thus there are at most $L_i$ classes including the at most $s_i$ neighbourhood removals. This proves the ceiling by induction using (3), since ordinary multipliers together cost at most $q_i^{-k_i}\le e$. Every selected class has maximum original induced degree at most $b_i$, by the designated codegree at its pivot or by restriction of a previous class of this stage.

For any edge set $D$ write $B_i(D)$ for its expected sum of endpoint weight products just after stage $i$. Then
$$
 \boxed{\quad B_i(D\cup P_i)\le e B_{i-1}(D)
       + 8e^2 H_{i-1}^2 r_iNk_i/s_i
       + H_i^2 b_i Nk_i/2 .\quad} \tag{4}
$$

To verify this, condition on all starting weights $u$. Until a pair is selected together in a class of this stage, call it fresh, including on the diagonal. At a fixed step its expected product times freshness is at most $e u_xu_y$. Only ordinary retention can preserve a positive fresh product at a joint update, costing at most $1/q_i$ in conditional expectation. An update at only one endpoint preserves the mean. This gives the first term after averaging.

If $Z>|V|$, each remaining point shares classes with at most half the remaining mass. Hence $Z^2$ is at most twice the fresh ordered product sum on $V$. Otherwise it is at most $|V|^2$. Consequently
$$
 \mathbb E[Z^2\mid u]\le |V|^2+2e\left(\sum_{x\in V}u_x\right)^2
                 \le (1+2e)H_{i-1}^2|V|^2.
$$
At an edge's last designation in this stage its fresh cost comes only from the ordinary outcome. The designated edges in the remainder have total weighted cost at most $Z^2/s_i$ before rescaling. Subsequent fresh products cost at most another factor $e$. Summing gives the second term using $e(1+2e)/q_i\le8e^2$ and $\sum |V|^2\le r_iNk_i$. All nonfresh edges together number at most $b_iNk_i/2$ pathwise, proving the last term. In particular old nonfresh edges are carried into the next stage by their **expected bill**, with no independence assumption.

For $m$ stages, let $F$ be additional edges such that $F\cup\bigcup_i P_i$ contains all original bare edges on $X$. Let $U$ count original triangles avoiding that union. Denote the last two terms in (4) by $E_i$ together. For $0<\rho\le1/H_m$,
$$
 \rho N f\left(\frac{2\rho}{N}
    \left(e^m |F|+\sum_{i=1}^m e^{m-i}E_i+\rho H_m^3 U\right)\right)\le C,
 \qquad f(v)=c\log(v+2)/(v+1). \tag{5}
$$
Indeed iterate (4) starting at $F$. Select independently given terminal weights with probabilities $\rho w_x$. Keep selected union edges and a side per remaining selected triangle. The expected order is $\rho N$ by mean preservation. Every independent set is originally safe. Apply the [independence input, Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5) with outcomes weighted by order as in [ResidualGraph](ResidualGraph.md#2-sampling-sets-containing-triangles).

## 3. Two compatible scales

Use the following choices with fixed $B>0$.
$$
\begin{array}{c|cc}
 &1&2\\\hline
 r_i&Ct^A&Cl^A\\
 b_i&BC/g&C^{1-\alpha}\\
 k_i&\lfloor h/(64(A+5))\rfloor&\lfloor\alpha g/(64(A+5))\rfloor\\
 s_i&\lceil t^{A+2}\rceil&\lceil l^{A+3}\rceil\\
 H_i&l^{1/8}&C^{\alpha/12}
\end{array}
$$
For (3), $\log(2k_1L_1)\le(A+4)\log t$ and $\log(2k_2L_2)\le(A+5)t$ eventually. The respective costs $k_i\log(2k_iL_i)$ are at most $t/64$ and $\alpha l/64$, leaving room for the incoming weights. In units of $NC$ the errors satisfy
$$
 E_1/(NC)=O(k_1/t^2+B k_1 l^{1/4}/g),\qquad
 E_2/(NC)=O(k_2 l^{-11/4}+k_2 C^{-5\alpha/6}).
$$
Both vanish. If $N\ge\eta n/2$ and $U\le NCb$, use $\rho=C^{-1+\alpha/4}$. The triangle cost in (5) is at most $NC^{1-\alpha/2}$. For its argument $v$, first $1+v\ge c\rho N\log(2)/C=\Omega(C^{\alpha/4}/l)$ by [Ramsey growth](https://arxiv.org/abs/1302.6279). Substitution gives $1+v=\Omega(\rho C)$. Therefore
$$
                         |F|\ge\lambda nC \tag{6}
$$
for a fixed $\lambda>0$ independent of $B$. The sufficiently large cap threshold can depend on $B$.

## 4. Construct in reverse order

First remove and record lists for stage **2**. While the second bound of (1) fails with constant $K_0$, record the offending set and remove all currently counted edges, keeping the original codegrees frozen. The sum of recorded sizes is at most $ng/(2K_0)$ since $\Delta(G)\le C$ by neighbourhood safety. Take $K_0$ large enough that at most $\eta n/4$ points exceed $k_2$ memberships. In the remaining graph $R_0$,
$$
 \sum_{xy\in E(R_0)}d_{V(G)}(xy)=\sum_v e(R_0[N_G(v)])\le K_0 n C^2/g .
$$
Indeed every original neighbourhood has size at most $C$ and is triangle-free. Choose $B$ large enough that $K_0/B\le\lambda/4$. Delete all edges with original codegree above $BC/g$, costing at most $\lambda nC/4$.

Now remove and record lists for stage **1**. While the first bound of (1) fails with constant $K_1$, record the offending set and remove **all** its remaining edges. These all qualify for stage 1 because the preceding global deletion bounded even their original codegrees. Recorded sizes sum to at most $nh/(2K_1)$. Take $K_1$ large enough that at most $\eta n/4$ points exceed $k_1$ memberships. This gives $R$ and (1) with $K=\max(K_0,K_1,B)$.

Take $\beta=\lambda/16$ and any allowed $W$ and deletions. Restrict to $X$ of points in $W$ meeting both membership bounds. Use both recorded lists on $X$ in (5). Put the global high-codegree deletions and further deletions on $X$ into $F$.

If at least $2\beta nC$ original bare edges remain on $X$, prune vertices of bare degree less than $\beta C$, losing at most $\beta nC$ edges. This gives the first type of $J$. Otherwise put all those bare edges into $F$. On the remaining graph of $X$ alternately remove a vertex of current degree less than $\beta C$ or an edge in fewer than $b$ current triangles until neither is possible. Put edges lost to vertex removals into $F$, costing at most $\beta nC$. If fewer than $\beta nC$ edges survive put those into $F$ too. Then $|F|\le(\lambda/4+5\beta)nC<\lambda nC$. Every triangle avoiding both lists and $F$ was lost at a low-triangle edge removal, so $U\le NCb/2$ by charging its first removed edge. This contradicts (6) and gives the second type.

The two scales give expansion without deciding whether either type can occur in a maximum-order counterexample. The graph $R$ is for counting only. No intrinsic safe rank comparison for $R$ is assumed. [Exact checks](two_scales.py) test the stage boundary, conditional estimates and mixed removals. They do not certify the asymptotic inputs.
