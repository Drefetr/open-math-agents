# Keeping the two sets of tops on the same host

These conditional tests start at the equality of [94 §2](../94-synthesis/Bridge.md). They give local information before the global contradiction in [README](README.md). Use $a+b=C$, $\min(a,b)=12$, $|A|=M(a)-1$, $|B|=M(b)$, $M(C)=M(a)+M(b)+13$, and fifteen labels $Z$. The names follow the deficiency. Throughout, comparison below $C$ is used for order alone. There is no optimization and no crossing insertion.

## 1. Bare incidences and actual witnesses

Suppose the edges from labels to shores are bare. Each row $P_x=N_A(x)$ or $R_x=N_B(x)$ is independent. Every $B+x$ exceeds the order at budget $b$, so an increasing selection exists and $A+x$ is blocked. Each $P_x$ hits every $A$-top. In the restriction to $A+x+y$ a putative edge $xy$ is bare. The cap would be at most $a$, contradicting its order. Thus $Z$ is independent and all triangles lie in shores.

Write $P(Y),U(Y)$ for the two unions of rows. Define
$$
 f_A(Y)=a-\rho(A-P(Y)),\quad f_B(Y)=b-\rho(B-U(Y)),\quad
 g(Y)=f_A(Y)+f_B(Y)-|Y|.
$$
We have $g(Y)\ge0$ for **every** $Y\subseteq Z$, since the two maximizers can take exactly the same $Y$. The following are the [84 tests](https://github.com/Drefetr/open-math-agents/blob/96bbc2fa43f0dc7b7ca443b39daf380518e9a474/RamseyRelative/Parallel/84-rows/Rows.md) at the new budgets.

* Any two independent hits $I,J$ of all $A$-tops intersect. Otherwise add adjacent sites with these rows over $A$. The added edges are bare and the cap stays $a$, impossible. Add nonadjacent sites instead, even allowing $I=J$. The forced increase needs both, so one safe $(a-1)$-set avoids their union. This works for any family $W$ with $P(W)\subseteq I\cup J$, even if individual rows split. In particular $f_A=1$ on singles and pairs.
* Every independent set in $B$ can be avoided by a top, by adding one site on that row. But every pair of $B$-rows hits all tops by $g\ge0$. For any $x$ choose **one** top $T$ missing any specified independent enlargement of $R_x$. It meets the other fourteen rows. If $x\in W$ and $f_A(W)=1$, for every $Y\subseteq W-x$ we have
  $$
  |T\cap U(Y)|=|T\cap U(Y+x)|\ge f_B(Y+x)\ge |Y|.
  $$
  The first inequality deletes the trace from that very top. Thus there are distinct representatives on $W-x$ in $T$. In particular, if the points of $U(W)-R_x$ missing $R_x$ form an independent set, enlarge by them and all representatives see $R_x$.
* If $T$ meets two other rows solely at the same point, the triple has $f_A\ge2$. Each of its $A$-rows contains a point seeing both other rows. Otherwise split that independent row pointwise between the other two hits, obtaining a common avoiding set. Conversely every covered triple forces distinct representatives for every allowed extension. This argument does not identify the tops chosen for incompatible extensions.

Here and below an independent site row makes the new incident edges bare and creates no old triangle. On a restricted shore one first recomputes the old markings. Any intrinsic selection then lifts to ambient safety.

## 2. The tight family and both orientations

Write $h_B(Y)=|Y|-f_B(Y)$ and $F_B(W)=\max_{Y\subseteq W}h_B(Y)$. A common avoiding $(a-1)$-set gives $F_B(W)\le1$. Whenever $F_B(W)\le1$, adjoin a new point $p$ adjacent precisely to $W$ over $B\cup W$, forming $H$. Its cap is at most $b+1<C$. A vertex $q\in B$ with four independent marked neighbours in $B$ exists by [77 §1](../77-synthesis/Bridge.md). Keep any such four and delete $q$ and the rest of its neighbourhood. Every safe selection in the remaining domain can take $q$, so the domain has order at most $M(b)$. Thus
$$
 |W|+1\le\min(\Delta(b+1),b-2),\qquad
 d_B(q)+|N_W(q)|\ge |W|+4 .
$$
Here $d_H(q)\le b+1$ by neighbourhood safety. The same return on $A+x$ gives $\Delta(a)\le a-3$. Merging at $a-1,b+1$ gives
$$
 \Delta(b+1)\le\Delta(a)+12-\min(a-1,b+1).
$$

Thus $|W|\le9$. If $a=12$ and $|W|=9$, then $\Delta(a)=9$ and $\Delta(b+1)=10$. Since $M(11)\ge52$ by 94 and $M(12)\le61$ by the order ceiling, this forces $M(11)=52,M(12)=61$. If $b=12$ and $|W|=9$, then $\Delta(13)\ge10$ and $d_B(q)+|N_W(q)|=13$ for every such $q$.

Consequently every ten labels contain an inclusion-minimal $Y$ with $h_B(Y)\ge2$. Necessarily $h_B(Y)=2$ and $f_B(Y-x)=f_B(Y)$ for each $x\in Y$, by monotonicity of the loss. We have $f_A(Y)\ge2$. Join labels when the union of their $A$-rows contains an edge. A bipartition on $Y$ would give two independent hits covering $P(Y)$, repeating one if needed. This locates an odd cycle **inside the demand**.

**Further restriction for $b=12$ and nine labels.** In fact $\Delta(12)\le8$. In $H$ of order $M(12)+10$ and cap thirteen no vertex has five independent marked neighbours, since the same return would remove at most nine vertices. Take a minimal unsignable edge witness $Q$ in $B$. For $uv\in E(Q)$ let $c$ count common neighbours in $H$. They are independent marked neighbours, hence $c\le4$. Let $i,j$ be the largest sizes of independent sets of marked neighbours exclusive to the two ends, excluding the ends themselves. Delete the ends, their common neighbours and all exclusive neighbours except two such sets. The cost is
$$
              d_H(u)+d_H(v)-c-i-j .
$$
Both ends return together to any ambient-safe selection left over. No triangle uses both, and the retained neighbourhood of each end is independent. Thus the remainder has rank at most eleven.

Some edge has $c+i+j\ge8$. For $c=4$, both ends have at least three exclusive marked neighbours since $d_Q\ge8$, so each has two independent ones. Otherwise all $c\le3$. The incidence inequality of 94 §1 gives $\sum_{uv\in E(Q)}c_Q(uv)\ge3|E(Q)|$ by counting triangle incidences. Therefore $c_Q=c=3$ everywhere. Each link in $Q$ is cubic, so every degree is even, and positive excess gives an end of degree at least ten. At an incident edge this gives at least six exclusive marked neighbours there, with three independent, and at least two independent ones opposite. This proves the claim. Cost at most eighteen now gives $M(12)+10-18\le M(11)$. In particular **the tight nine cannot occur when both ranks are twelve**, without using the new twelve-rank gain.

## 3. What the last six rows must do

Here is a reusable extension test. For $X\subsetneq Z$ with $k=f_A(X)<a$ (allowing $\Delta_0(a)=0$), write $A'=A-P(X)$. If some $z\notin X$ has $f_A(X+z)>k$, then $P_z\cap A'$ hits every top on $A'$, giving
$$
                         |P(X)|\ge\Delta_k(a).
$$
Indeed $A'+z$ still has rank $a-k$, so its order is at most $M(a-k)$. At equality $A'$ is one short. The two-site test over $A'$ gives pairwise intersection of all these restricted hits and $f_A(X+y+z)=k+1$ for any two such labels. The lifted set is ambient-safe, and the upper bound on its size follows from either hit.

Take $|W|=9$ and $f_A(W)=1$. Every outside label qualifies since every ten require loss at least two. Thus $|P(W)|\ge\Delta(a)$. At equality the six outside labels all lift in pairs even after deleting $P(W)$. There is also a rigid description of $P(W)$ itself.

* Each row there has size at least $\Delta(a)-1$ by the order of $A-P_x$. Thus each row omits at most one point of $P(W)$. Every point belongs to some row, so the maximum degree in this union is at most one. All edges must meet the omitted point of any fixed row, so there is at most one edge. An independent union would combine with any outside row to cover ten by two hits.
* Hence there is precisely one edge $uv$. The rows are the two types $P(W)-u$ and $P(W)-v$, both present. Each of $A'+u,A'+v$ has rank $a-1$ by one of the original hits. But $A'+u+v$ has order $M(a-1)+1$, so its intrinsic increase uses both ends and $uv$ is marked there. No outside label $z$ sees either end. Otherwise say $zu$ is bare and $A'+z+u$ has the same excessive order with both single enlargements blocked.

## 4. Erasing fixed contacts

For a bare contact $xu$ with $u\in H_0$ on one shore, use $K_0$ for the other and write $r,s$ for the ranks. Erasing this edge changes no other marking. A $(C+1)$-witness exists after erasure **if and only if** for some $Y\ni x$ with $g(Y)=0$ there is a safe selection of $r-f_{H_0}(Y)+1$ points on $H_0$ meeting the contact union of $Y$ only in $u$, with $x$ the only neighbour of $u$ in $Y$.

Indeed every witness uses both ends. Delete $u$ to bound the shore contribution, and bound the other by $s-f_{K_0}(Y)$. Since $g(Y)\ge0$, equality holds in both bounds. Conversely add the same $Y$ and an arbitrary maximizing selection off the other union. Dropping $x$ from the witness also forces
$$
 g(Y-x)=0,\quad f_{H_0}(Y-x)=f_{H_0}(Y)-1,\quad
 f_{K_0}(Y-x)=f_{K_0}(Y).
$$
The first loss drops by at least one and the other cannot increase. No global criticality follows from having a cut. Still, if $|P_x|=\Delta(a)-1$, **every** contact of $P_x$ has a witness on $Y=\{x\}$. For each $u\in P_x$ the domain $A-(P_x-u)$ exceeds $M(a-1)$ and any resulting $a$-set must use $u$. This applies to all nine rows in the equality shape of §3.

**A simultaneous family on the full side.** Adapt [85, RankEleven §7](https://github.com/Drefetr/open-math-agents/blob/6e1828b8c932a7ea9dfe78d028384400a4f92ad6/RamseyRelative/Parallel/85-critical/RankEleven.md) with $b=12$, $|W|=9$, $f_A(W)=1$. Fix the same avoiding $(a-1)$-set throughout. For any $q$ as in §2 and any four qualifying neighbours $I$ put
$$
 R=(B-N_B[q])\cup I,\qquad W'=W-N_W(q),\qquad D=R\cup W'\cup\{p\}.
$$
The saturated return removes exactly $13+1-4=10$ vertices from $H$, so $|D|=M(12)$ at ambient rank at most twelve. Also $\rho(R)\le11$ by returning $q$ inside $B$. For each $x\in N_W(q)$ enlarge $R_x\cap R$ to **any** independent row $L$ in $R$. Install a site over the restriction to $D$ with row $L\cup\{p\}$. Its forced thirteen-set gives a twelve-set on $D$ missing the row, using a nonempty $V\subseteq W'$. Restore $q$, add $x$ and the fixed avoiding set. This gives $12+2+a-1=C+1$ with sole defect $xq$. All these erasures are therefore critical, with witnesses inside the same nine labels. This uses no minimum-bare assumption.

## 5. Marked incidences

For a safe label set $Y$, replace $f_H(Y)$ by the rank of $H$ minus the largest size of a shore selection jointly safe with **this** $Y$. The sum inequality survives by anticompleteness. The full order of $B$ still forces each $A+x$ blocked, and $A+x+y$ must increase intrinsically using both labels. Hence every pair is safe with loss exactly one on $A$ and at least one on $B$. An edge of two labels now requires a witness in $A$ in that restriction. Larger label sets need not be safe by this argument.

Unions of neighbours need no longer describe losses. The independent-hit installations, extension splits, bare erasure criterion and odd-cycle deduction cannot simply be applied to marked rows. For independent $W$ the padding in §2 still works with the joint losses, since intrinsic selections lift and the edges from $p$ are bare. The two-centre bound there uses the recomputed markings in $H$, and the four marked neighbours in $Q$ remain available whenever chosen independent in the actual graph. For the global conclusion only the simultaneous blocked enlargements and the resulting full-order rank-twelve domain are needed. The order ceiling and construction in [README](README.md) preclude coexistence of the whole system even with marked contacts. No local contradiction for each isolated triple is asserted.
