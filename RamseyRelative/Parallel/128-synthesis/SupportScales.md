# Clearing shared nomination supports at many scales

A large conflict degree at a paid point can come from very few
disagreements. Those can be cleared together. For fixed nominations
and bounded payments, resistance at Ramsey order requires a much
more distributed obstruction. In **every** fixed interval of activation
exponents, a positive fraction of the entire available incidence
budget must occur at the corresponding loads, on both sides of the
same nominations. This holds even after restricting to any dense
subpool.

The proof prices the better of paying a common support and discarding
individual users. The conclusion is a comparative payment into one
prescribed maximum. It does not by itself fund an order gain.

## 1. What one deletion clears

Use [SharedCompletion, §§1–2](SharedCompletion.md). In a four-clique-free
graph of safe rank $C$, fix a maximum $R$ and a disjoint safe $T$ of
deficit $d$. Safety excludes original bare edges and triangles. Write
$p(Y)$ for minimum omissions from $R$ to admit $Y\subseteq T$, and
$H_T=\max_Y(p(Y)-|Y|-d)$. After the greedy cleaning of $Z$ from $R$,
put $R'=R-Z$ and
$$
      D=H_T+2d+|Z|\le 5H_T+6d .
$$
For $b$ outsiders use the local choices of that paper. User $x$ pays
$P_x\subseteq R'$, ordinarily omits $U_x\subseteq R'$ and $D_x\subseteq T$,
and records the required opposite blockers or centres. Recorded
targets avoid its own ordinary omissions. Write $F$ for the original
edges on users plus all disagreements of a record with another
ordinary omission. We have $2e(F)\le Cb+6C^3$.

First, the suggested random ordering in each payment class $B_r$
gives inclusion probability $1/(1+\deg_{F[B_r]}x)$. Thus at first failure
order $n>M(C)$, if $H_T+d=o(C/\log^2 C)$, all but $o(n)$
members of any dense pool with $|P_x|\le k$ for fixed $k\ge1$ have
$$
       \max_{r\in P_x}(1+\deg_{F[B_r]}x)
          > (C/\log^2 C)^{1/k}/\log^3 C .
$$
Indeed the opposite bound satisfies SharedCompletion (4), including
empty lists by the empty product convention. This counts actual
neighbours, which may include original edges.

For **any** independent set $X$ in the original graph, collect the
$R'$ ends of all disagreeing nominations inside $X$ into $Q$. These
are actual crossing edges $rt$ with $r\in U_x,t\in D_y$ for some
users, recorded in one direction or the other. Then
$$
             |X|-\left|\bigcup_{x\in X}P_x\right|-|Q|\le D.       \tag{1}
$$
Move every occurrence of a point of $Q$ from ordinary omission to
payment, dropping the records sourced at those occurrences. A record
from $T$ may still point to a paid point, which is harmless. There is
no remaining disagreement. Apply SharedCompletion (2). Equivalently
one can delete these points just from the common completion inside
$R$. There is **no** intrinsic graph deletion here and no change to
which edges have tips.

## 2. A simultaneous alternative with overlapping payments

Encode the payments by a set $E_x$ of at most $k$ tokens per user,
each token paying one specified point, covering $P_x$. Let $m$ be
the number of tokens used. For instance one token per paid point
always works. Write $I_{xy}=E_x\cap E_y$.

For each nonempty $I$ and point $r$, count in $q_{Ir}$ the unordered
pairs with **exact** intersection $I$ having a disagreement supported
at $r$. Count the pair only once there, even with several witnesses.
One can subdivide a bin, e.g. by actual nomination $rt$, or assign
each pair to several bins if clearing all of them suffices. For
subdivision by edge include every disagreeing edge. Denote the
resulting counts by $q_i$, the common token set by $I_i$, and
$j_i=|I_i|$. Put $e_0$ equal to the number of edges of $F$ with
empty intersection and let $g_j$ count **original** edges with
intersection size $j>0$. For $0<\lambda\le z^k$, $0<z\le1$,
$$
 \boxed{\displaystyle
 D\ge \lambda b-mz-\lambda^2 e_0
      -\lambda^2\sum_{j=1}^k g_j z^{-j}
      -\sum_i\min\{z^{j_i},\lambda^2 q_i z^{-j_i}\}.}             \tag{2}
$$

Activate tokens independently with probability $z$. If all its tokens
are active, take $x$ with independent probability $\lambda/z^{|E_x|}$.
The marginal is $\lambda$, and the pair probability is exactly
$\lambda^2 z^{-|I_{xy}|}$. Remove one user per sampled original edge
and per sampled empty-intersection conflict. For each remaining bin
we can discard one user per sampled disagreeing pair, or pay its
support once if needed. The latter requires all tokens in $I_i$
active. These two expected upper bounds give the minimum in (2).
All deletions can be united, and repeated payments at the same point
cost only once in (1). Initially activated tokens cover every original
payment of the retained set. Take expectations in (1). No independence
between bins is used.

## 3. What must survive throughout the range

Here is the scale calculation for **common nominations**.
Fix the at most $3C$ nominated edges of
[PrescribedCompletion](PrescribedCompletion.md) on $R',T$.
Take any local link covers with at most $k$ doubly omitted
nominations per user. Use each such edge as a token paying its
$R'$ end and remove paid ends from ordinary omissions. The two
ends of each token are neighbours of every user of it, so its users
are independent by four-clique-freeness. Hence $m\le3C$ and $g_j=0$.
Use bins $(I,f)$ for actual disagreeing nominations $f=rt$.

Suppose $n>M(C)$, $b=\Omega(n)$, and $D=o(C/\log^2 C)$ along a
sequence with $C$ tending to infinity. Use natural logs. For
$0<a<b_0<1/k$ and a fixed sufficiently small $\epsilon>0$, form
the window
$$
 \mathcal W=\{i:C^{1-j_i b_0-\epsilon}\le\sqrt{q_i}
                          \le C^{1-j_i a+\epsilon}\}.
$$
Then
$$
 \boxed{\displaystyle
 \sum_{i\in\mathcal W}\frac{\sqrt{q_i}}{j_i}
    \ \ge\ \left(\frac{b_0-a}{2}-o(1)\right)b\log C .}            \tag{3}
$$
The right side is $\Omega(C^2)$ by [Ramsey growth](RankLoss.md).
In particular this is an upper test for the existence of a large
payment. If the mass misses the bound by a fixed fraction and
$d=o(C/\log^2 C)$, then $H_T=\Omega(C/\log^2 C)$.

**Incidence budget.** Let $u_i,v_i$ count users containing $I_i$
who ordinarily omit respectively $r,t$ on $f$. These sides are
disjoint, $q_i\le u_iv_i$, and
$$
             \sum_i(u_i+v_i)\le 6(2^k-1) C^2.                    \tag{4}
$$
Each endpoint has at most $C$ neighbours by neighbourhood safety,
and each user contributes to at most $2^k-1$ intersections per edge.
This also bounds $\sum_i\sqrt{q_i}$ by a constant times $C^2$.

**Proof of (3).** Take $\lambda=c/(C\log C)$ for a small fixed
$c>0$ and $z=C^{-s}$, $a\le s\le b_0$. Then $\lambda\le z^k$ for
large $C$, $mz=o(\lambda b)$, and $\lambda^2 e_0=O(c)\lambda b$
by the bound on $F$ and $b=\Omega(C^2/\log C)$. Divide (2) by
$\lambda$ and integrate over $s$. For $q_i>0$ the integrand of
one bin is
$$
 \sqrt{q_i}\exp(-|j_i s\log C+\log(\lambda\sqrt{q_i})|).
$$
Its integral over the entire real line equals
$2\sqrt{q_i}/(j_i\log C)$. Outside the window the contribution on
the given interval is at most $C^{-\epsilon/2}\sqrt{q_i}$ for
large $C$, negligible in total by (4). Thus (3) follows by taking
$c$ arbitrarily small after the asymptotic limit. For the quantitative
contrapositive fix $c$ small compared with the shortfall and keep
$D/\lambda$ in the integral.

**Balance and locality.** Even restricting to bins with
$u_i+v_i\le K\sqrt{q_i}$ leaves $\Omega(C^2)$ mass for a sufficiently
large fixed $K$, by (4). Thus both ordinary lists are comparable to
$\sqrt{q_i}$ and a constant fraction of their product actually
disagrees with that exact intersection. At least $\Omega(C)$ distinct
nominations occur, since each contributes $O_k(C)$ incidences.

There is also a local density statement. For every fixed $\eta>0$ there is a
constant $c_\eta>0$ such that fewer than $\eta n$ users occur on
fewer than $c_\eta\log C$ nominations in window bins (as members
of either list). To see this, reapply (3) to a putative exceptional
pool with half the window padding. Its counts can only decrease.
Bins exceeding the original upper cutoff contribute negligibly to
the restricted sum, by the factor $C^{-\epsilon/2}$ and (4) in the
original pool. The remaining bins already qualified originally.
Count the restricted incidences using at most $2^k-1$ per user per
nomination and $n=O(C^2/\log C)$ here (also a consequence of (3)
and (4)). This proves the density assertion. No universal lower
constant for a vanishing exceptional fraction is needed.

### One token gives the binary entropy constant

For $k=1$ an edge bin has $q_i=u_iv_i$: all opposite users
sharing this token disagree along the nominated edge. Ignore
zero bins. Conditional on activation, users in this class are
sampled independently with probability $p=\lambda/z$. Pay once
only when **both** sides occur. The cost replacing the minimum
in (2) is exactly
$
       z[1-(1-p)^{u_i}][1-(1-p)^{v_i}]
$
before any user deletions. It is bounded by the old minimum.
Uniformly in the integration interval $p=o(1)$, so
$-\log(1-p)\le (1+o(1))p$. With $w=(1+o(1))p$ using a common
upper factor, the integral after division by $\lambda$ is at most
$
 \frac{1+o(1)}{\log C}
 \int_0^\infty\frac{(1-e^{-u_i w})(1-e^{-v_i w})}{w^2}\,dw
 =\frac{1+o(1)}{\log C}
 [(u_i+v_i)\log(u_i+v_i)-u_i\log u_i-v_i\log v_i].
$
Indeed $ds=dw/(w\log C)$. The integral also equals the integral
of $1/(x+y)$ on $[0,u_i]\times[0,v_i]$ by expanding the two
factors as integrals. Outside the window use the old tail bound.
Since the bracket is at most $(u_i+v_i)\log 2$, we obtain
$
       \sum_{i\in\mathcal W}(u_i+v_i)
          \ge (b_0-a-o(1)) b\log_2 C .
$
Thus the entropy requirement in SharedCompletion localizes to
each power interval with the full binary constant. The tree in
section 5 uses one incidence per user per binary level.

## 4. Adaptive nominations and original edges

With arbitrary local choices we can still force a scale test
involving **only nomination disagreements**, even if co-users are
adjacent. The window truncation via (4) need not be available.
Here is one uniform version. Use one token per paid point initially.
In each token class the original graph is triangle-free, being in
a neighbourhood. Choose fixed
$$
       0<\delta_0<\cdots<\delta_{k+1}<1,\qquad
       k\delta_i<\delta_{i+1}.
$$
At stage $i$ in each class, repeatedly remove the current open
neighbourhood of a vertex of current degree at least
$C^{1-\delta_i}$. Store each removed set separately as an independent
part. Through this stage there are at most $C^{\delta_i}$ parts per
class since initial size is at most $C$. Use the same peeling for
the whole argument.

Some stage $i+1$ with $0\le i\le k$ is missed by at least $b/(k+1)$
users on **all** their tokens. Each user can be removed at most
$k$ times in total. Restrict to these users, of number $b'$. Refine
each old token by its part through stage $i$, or by the residual
class after stage $i+1$. Thus
$$
   m\le C(1+C^{\delta_i}),\qquad
   \sum_{j>0}g_j\le kb'C^{1-\delta_{i+1}} .
$$
Choose $\delta_i<a<b_0<\delta_{i+1}/k$. Both the token cost and
the positive-intersection original edge cost in (2) are now
$o(\lambda b')$ uniformly. Under the same small-payment and density
hypotheses, integrate as before with bins $(I,r)$, **without
truncation**. For the selected pool,
$$
 \sum_{q_l>0}\frac{\sqrt{q_l}}{j_l}\,
 \frac12\int_{j_l a\log C+\log(\lambda\sqrt{q_l})}^
             {j_l b_0\log C+\log(\lambda\sqrt{q_l})}
                         e^{-|t|}\,dt
 \ \ge\ (1-O(c)-o(1))\frac{b_0-a}{2} b'\log C .                  \tag{5}
$$
Here $c$ is fixed as in section 3. The interval can depend on the
chosen stage. Formula (5) quantifies how much shared support must
remain after peeling. In particular large degrees caused purely by
original edges cannot explain resistance. For arbitrary records a
point may use many different nominations across users, so we do
not assert the balanced incidence conclusion in this generality.

## 5. Why clearing can break even

Modify the [SharedCompletion control](SharedCompletion.md#4-a-separation-with-every-outsider-failing).
Keep its eight-point core with all private tips and leaves and
**one** six-point module. Keep the common outsider contacts to the
eight points and three module leaves. Index the independent outsiders
by the $m=2^h$ leaves of a complete binary tree. For every internal
node add a fresh bare pair $r,t$ in $R,T$ respectively. Join every
leaf below its left child to $r$ and every leaf below its right
child to $t$. These contacts are bare. There are no other new edges.
The graph stays four-clique-free.

The new maximum $R$ has size $C=18+m-1$, with $d=8$. Indeed if
$s>0$ outsiders are selected, precisely $s-1$ nodes branch on
their paths (suppress unary nodes). Their pairs lose both choices,
all other pairs contribute at most one, and the module loses one
as in the original control. These losses cover all $s$ outsiders.
With none selected the old bounds add directly. Moreover
$p(Y)\le18+|Y\cap T_{\rm tree}|$ for every $Y\subseteq T$ by
dropping the old part of $R$ and the corresponding tree partners,
so $H_T\le10$.

Use the original common payment at point zero and the same ordinary
omissions, adding the forced bare neighbour on every path pair.
The old local test still fails on the core. Each pair of users has
a disagreement exactly at its branching node among the tree
nominations. All users share the payment. To clear the disagreements
among **any** $s>0$ users costs exactly $s-1$ additional tree
supports, even if either shore may be charged per node. With the
common payment there is no surplus. At depth $l$ there are $2^l$
bins with $\sqrt q=m/2^{l+1}$, giving mass $m/2$ at every level.
This realizes the spread over scales, though the graph has only
linear order and no claim to the Ramsey-order incidence total.

The remaining gap is whether many such distributed systems can
coexist at Ramsey order on the **same** $O(C)$ nominations, or
whether their common supports can then be charged more efficiently
than (2). Even a positive comparative payment still needs a separate
order argument such as the conditional test in
[DeficitRoutes](DeficitRoutes.md).

[Checks](support_scales.py) compare the simultaneous bill with exact
sampling and exercise the tree construction.
