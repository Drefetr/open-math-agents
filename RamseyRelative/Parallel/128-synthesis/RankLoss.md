# Rank loss and separated selections on sublinear scales

The closed-neighbourhood screen suggested after [TracePayments](TracePayments.md) puts a linear individual deficit in a short window. There is also a route to separation with **no individual deficit assumption**. A random deletion either buys a smaller cap or forces many separated inclusion-maximal selections through the prescribed points. The exact test uses the actual Ramsey difference.

It applies unconditionally at all sublinear scales above a logarithm in one positive-density induced region inside either expanding alternative of [TwoScales](TwoScales.md). The rank there is local. Applying the test at the original cap requires a price condition given below.

## 1. The price through a vertex

Use a four-clique-free graph $G$ of [maximum order](DistanceRecovery.md) $n=L(C)=M(C)+e$ at the least failing cap $C$, with $e>0$. Write
$$
 B_j=n-M(C-j),\qquad 1\le j\le C.
$$
Deleting fewer than $B_j$ vertices leaves intrinsic safe rank greater than $C-j$. Intrinsic safety excludes triangles and edges having no tip in the graph under consideration. Recompute after induced deletions. Every intrinsically safe selection remains safe in the larger graph.

After deleting $Y$ of size $k$, let $H=G-Y$ and let $d$ be $C$ minus the largest size of an intrinsically safe selection through $x$ in $H$. Let $P$ contain every bare neighbour of $x$ in $H$ and a minimum vertex cover of the triangle link at $x$. Then
$$
 M(d+1)+e\le B_{d+1}\le k+1+|P|\le k+1+C,                         \tag{1}
$$
taking $P$ to be exactly this union. The first inequality uses disjoint union. After removing $x$ and $P$ every surviving selection can take $x$ back in $H$, proving the second by smaller-cap comparison. The last uses safety of the whole neighbourhood in a four-clique-free graph. This is the [return price](SuccessiveReturns.md) with the additional gain $d$.

By [classical Ramsey growth](https://arxiv.org/abs/1302.6279), $M(t)=\Theta(t^2/\log(2t))$. Consequently $d\ge\epsilon k$ implies $k=O_\epsilon(\sqrt{C\log C})$, since $d<C$ and $k^2=O_\epsilon((C+k)\log(2C))$. Moreover this case forces $B_j\le C+k+1$ simultaneously for every $j\le d+1$. It cannot occur for $k/\log C\to\infty$ if even one $j$ comparable to $k$ in this interval has $B_j\ge nj/C$.

## 2. Conditional selections and a deletion test

Work more generally in a graph $U$ of order $N$ and intrinsic rank $c$. Use any threshold $B_j$ such that losing $j$ ranks requires at least $B_j$ deletions. The actual minimum is allowed. Take $H=U-Y$, and any intrinsically safe $X$ in $H$, of size $t<j$. Remove $X$ and a set $P$ outside it meeting every forbidden pair or triple in $H$ that touches $X$. Taking $N_H(X)-X$ always suffices. Set
$$
 D=|Y|+t+|P|,\qquad V=V(H)-(X\cup P).
$$
Every intrinsic selection on an induced subset of $V$ extends by $X$ in $H$.

Consider all inclusion-maximal intrinsic safe sets of $H$ containing $X$ and of size at least $c-j+1+t$. Cover them by balls of one-sided radius $h$ with representatives $S$ from this family. A covered $T$ satisfies $|T-S|\le h$. Let $F$ be the number of balls. Choose $0\le r\le N-D$ with $D+r<B_j$. Then
$$
 1\le F\Pr\left(\mathrm{Hyp}(N-D,\min(c-t,N-D),N-D-r)
                         \ge c-j+1-h\right).                         \tag{2}
$$
Here the parameters are population, number of distinguished points and sample size.

Indeed delete a uniform $r$-subset of $V$. The survivors have an intrinsic selection of size at least $c-j+1$. Extend it by $X$ and then to a maximal $T$ in $H$. Its representative has at least $c-j+1-h$ points among the survivors. Each representative has at most $c-t$ points in $V$, giving (2) by a union bound. Equivalently, if the right side is below one, there is an actual deletion of $D+r$ points leaving rank at most $c-j$. In the original graph at the price of Section 1 this proves descent. Conditional expectations derandomize the choice given the covering list, by minimizing the sum of the remaining hypergeometric probabilities at each decision.

**A convenient range.** Suppose $1\le j\le c/8$ and
$$
 B_j\ge 11Nj/(8c),\qquad D\le Nj/(16c),\qquad t\le j/16 .
$$
Use $r=\lfloor5Nj/(4c)\rfloor$, $h=\lfloor j/16\rfloor$. For $N/c$ sufficiently large, $N-D\ge c$ and the mean number deleted from a padded representative of size $c-t$ is at least $6j/5$. The event in (2) requires at most $j-1+h-t\le17j/16$ such deletions. The hypergeometric lower-tail bound gives probability at most $\exp(-j/200)$. For completeness, the exponential moment of the deletion count at any negative argument is bounded by the with-replacement moment by the arithmetic mean bound on elementary symmetric means of the population weights. Markov and optimization give $\Pr(Z\le(1-u)\mu)\le\exp(-u^2\mu/2)$ for $0\le u<1$. Here $u\ge 11/96$ suffices.

A maximal packing at symmetric-difference distance greater than $h$ supplies a cover as above. Thus there are at least $\exp(j/200)$ pairwise separated **maximal** selections in this same $H$, all containing $X$. Subsets of one maximum cannot witness this result. For $U=G$ and $k=O(\sqrt{C\log C})$ the cost condition holds for arbitrary safe $X$ of size at most $\gamma j/\log C$ when $\gamma$ is sufficiently small and $C$ large, since $D\le k+(C+1)t$ and $n=\Omega(C^2/\log C)$. Only the displayed price hypothesis remains. No regularity of consecutive Ramsey jumps has been assumed.

## 3. Finding one induced region with all the prices

Start in any induced region $W$ of $G$ with $|W|\ge\eta n$ for fixed $\eta>0$. Among its nonempty induced subgraphs choose $U$ maximizing
$$
                            |U|/s(U)^{3/2},
$$
where $s$ denotes intrinsic safe rank. Then $N=\Omega_\eta(n)$, $c=\Omega_\eta(C)$, and simultaneously
$$
 B_j^{\rm loc}=N\left[1-(1-j/c)^{3/2}\right]                         \tag{3}
$$
is a valid deletion threshold for every $j$. Indeed $N\ge\eta n(c/C)^{3/2}$, and (3) follows by comparing any remaining induced subgraph with $U$. If $c<C$, smaller-cap comparison gives $N\le M(c)$, so $\sqrt{c/C}\log(2C)/\log(2c)$ is bounded below by a positive constant. First $c\le\sqrt C$ is impossible for large $C$, then $c=\Omega_\eta(C)$ follows. If $c=C$ the size assertion already holds.

For $j\le c/8$, the derivative of $1-(1-z)^{3/2}$ on $[0,1/8]$ exceeds $11/8$. Thus one and the same $U$ gives Section 2 for all these scales, all $k=O(\sqrt{C\log C})$ and all safe prescriptions of size at most $\gamma_\eta j/\log C$. In particular one may prescribe any single point once $j$ exceeds a sufficiently large multiple of $\log C$. Conversely by the local return argument $N(d+1)/c\le B^{\rm loc}_{d+1}\le k+1+c$ for individual deficit $d$ measured from $c$. Hence all such deficits are $O_\eta(\log C)$ there. The separation theorem works precisely where a linear deficit at larger sublinear budgets is unavailable.

## 4. What changes in the expanding region

Choose $W=V(J)$ for either alternative of TwoScales, inside any prescribed positive-density starting region. Since $e(J)\ge\beta nC$ and degrees are at most $C$, this $W$ qualifies. Use the induced **original** edges on $W$ and its subsets in Section 3. For two separated selections let $A$ be their symmetric difference. Then $j/16<|A|\le 2C$. With $l=\log C$, $t_0=\log l$, the expansion estimate of TwoScales applies throughout this size range. At least
$$
 \Omega(j\,l/t_0)\quad\text{in the bare case},\qquad
 \Omega(j\,t_0/\log t_0)\quad\text{in the triangle case}
$$
distinct points outside $A$ in $J$ have a neighbour whose selection status changes. In the triangle case every such contact has at least $C^{1-\alpha}$ tips in $J$ for the chosen exponent of TwoScales. These are changes of incidences. They need not change the truth of a blocking constraint. Outside points and tips may lie outside $U$.

The local size and separation proofs need only classical Ramsey growth. The last expansion conclusion inherits the independence preprint used by TwoScales. The selection of $U$ does not transfer maximum order or mark minimality to $U$. Its selections are originally safe, but need not be near the original cap. The open case is transferring this control to a profitable deletion in $G$, especially when the original price stays low on a whole sublinear interval.

[Finite checks](rank_loss.py) exercise the covering test, the conditional return, the price maximization and support changes under deletion.
