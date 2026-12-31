# A common obstruction without a prescribed pairing

[AdaptiveExchanges](AdaptiveExchanges.md) allows different covers for different outsiders but fixes the pairs before bounding the exceptional outsiders. Here one weighted optimum supplies **one residual base and one owner pool** before any pairing is chosen. Every compatible group is then priced, even if its exchanges are chosen after seeing the group. The price has an exception cost. We quantify exactly which points are set aside.

## 1. The simultaneous inequality

Use the [cleared cut](ExteriorContacts.md#1-one-clearing). The original safe rank is $C$, $S$ is safe of size $C$, and the only mixed conflicts between $S$ and the exterior $O$ are original triangles with two points in $S$. For $v\in O$ put $J_v=G[N(v)\cap S]$. For $A\subseteq S$ and $U\subseteq O$ let
$$
 \tau_A(U)=\text{minimum vertex cover size of }
                         \bigcup_{v\in U}J_v[A].
$$
For originally safe $U$ this is exactly the least number of omissions from $A$ permitting insertion of $U$.

Take any $B\subseteq S$, $s=C-|B|$, an originally safe pool $T\subseteq O$ and candidates $X\subseteq O-T$ with at most $L$ neighbours in $T$ each. Fix $0<\lambda,\mu<1$. Give points of $B,T,X$ respective weights $1,1-\lambda,1-\mu$. Maximize total weight over originally safe subsets of their union. Write one optimum as
$$
                 A\cup P\cup I,\qquad A\subseteq B,\ P\subseteq T,\ I\subseteq X.
$$
Write $a=|B-A|$. Comparison with $B$ and the original cap give
$$
 a\le (1-\lambda)|P|+(1-\mu)|I|,\qquad
                 \lambda|P|+\mu|I|\le s.                         \tag{1}
$$
Set $T'=T-(P\cup N(I))$ and $X'=X-N[P\cup I]$, using closed neighbourhoods in the second expression. Since all degrees are at most $C$,
$$
   |T-T'|\le |P|+L|I|,\qquad |X-X'|\le(C+1)(|P|+|I|).             \tag{2}
$$

**Theorem.** Simultaneously for every $Y\subseteq T'$ and $Z\subseteq X'$ with $Y\cup Z$ originally safe,
$$
          \boxed{\tau_A(Y\cup Z)\ \ge\
                      (1-\lambda)|Y|+(1-\mu)|Z|.}                \tag{3}
$$
Indeed $P\cup I\cup Y\cup Z$ is safe. The only potentially adjacent old and new points are in $P,Y$, which belong to the same safe $T$. Every mixed triangle with two base points and an old exterior point was already avoided. Hence one may delete a minimum cover from $A$ and add $Y\cup Z$ to the optimum. Optimality proves (3).

There is also a version with no exceptional points removed from $T-P$ or $X-I$. Given $Y\subseteq T-P$, $Z\subseteq X-I$ with $Y\cup Z$ safe, let $b(Y,Z)$ be the least weight of points of $P\cup I$ that must be dropped to make their remainder compatible with $Y\cup Z$. Then the same comparison gives
$$
 \tau_A(Y\cup Z)+b(Y,Z)\ge(1-\lambda)|Y|+(1-\mu)|Z|.             \tag{4}
$$
In particular the cost of interference is paid once on actual joint conflicts. This version does not require bounded $L$.

## 2. All short exchanges at once

Take a positive integer $h$, $\lambda=1/(2h+2)$ and $\mu=1/2$. By integrality, for $|Y|\le h$,
$$
 \tau_A(Y)\ge|Y|,\qquad
 \tau_A(Y\cup Z)\ge |Y|+\lceil |Z|/2\rceil
                       \quad(Y\cup Z\text{ safe}).                \tag{5}
$$
For even $|Z|$ the fractional subtraction is less than one, and for odd $|Z|$ it is less than one half. In particular no surviving $x$ can enter after exchanging at most $h$ owners for at most the same number of omitted points. Neither a matching nor an extension to one is required. For each choice of covers of the links on $A$, Hall holds on every subfamily of at most $h$ owners by the first inequality.

**Size in a stalled allocation.** Start with an original safe $T_{\rm all}\subseteq O$ of deficit $d$. Take a maximal allocation of $p$ disjoint pairs each to $m$ owners as in [AdaptiveExchanges](AdaptiveExchanges.md#1-a-common-pairing). Use $B=S-Q$ for the reserved endpoints $Q$ and $T$ the remaining owners. Then $s=2pm$, $|T|=C-d-m$, and each $J_y[A]$ for $y\in T'$ has matching number below $p$.

At first-failure order with $|O|=\Omega(C^2/\log C)$ take $X$ to consist of points outside $T_{\rm all}$ in $O$ with at most $L$ neighbours in $T_{\rm all}\cup S$. At most $2C^2/L$ candidates are lost to this test. Choose $L$ a sufficiently large constant times $\log C$ for a positive fraction, or $\omega(\log C)$ for all but a vanishing fraction. By (1) and (2),
$$
 |S-A|=O((h+1)s),\quad C-|T'|\le d+m+O((h+L)s),\quad
 |X-X'|=O(C(h+1)s).
$$
Thus when $(h+1)s\log C=o(C)$, $d=o(C)$ and $L=O(h+\log C)$ with $h=\Omega(\log C)$, the two sides have sizes $C-o(C)$ and we retain a positive fraction of outsiders. The parameter $h$ can be polynomial if $s$ is polynomially sublinear. The conclusion holds for all exchanges on these same remaining sets. It does not claim the exceptions are empty or that a different initial $B$ gives the same optimum.

## 3. Two endpoints that resist every continuation

Fix $x\in X'$ and an integer $r\ge1$ with $rL\le h$. Starting with $U=\varnothing$ and $D=\varnothing$, maintain $U\subseteq T'$, $D\subseteq A$, $|D|=|U|$, $U+x$ safe and $D$ covering every $J_y[A]$ for $y\in U$. Here $U+x$ denotes adjoining $x$.

While an edge of $J_x[A-D]$ remains, try **any** nonempty $V\subseteq T'-U$ of size at most $r$ with $U\cup V+x$ safe and a cover $F\subseteq A-D$ of the links of $V$ on $A-D$ of size at most $|V|$ which touches a remaining edge of $J_x$. Adjoin $V$ to $U$ and $F$ to $D$. The old and new covers together cover the union. Each step loses at least one distinct neighbour of $x$, so there are at most $L$ steps. In particular $|U\cup V|\le h$ whenever a step is attempted. Equality $|F|=|V|$ follows from (5).

This process **cannot** cover $J_x[A]$ since that would contradict (5) with $Z=\{x\}$. Every maximal run ends with a real triangle $xij$ on two surviving points. For either $v=i,j$ and every such compatible nonempty $V$ of size at most $r$,
$$
         \boxed{1+\tau_{A-(D\cup\{v\})}(V)\ \ge\ |V|+1.}         \tag{6}
$$
The left side is exactly the least number of new omissions if $v$ must be omitted. A smaller bill would continue the run. Equivalently, even deleting $v$ for free leaves the cover cost at least $|V|$. This is locally strict for a move required to take $v$. The two endpoints can depend on the earlier choices, and every maximal run has such a pair.

There is a path-free way to test (6) for fixed covers. Restrict to eligible owners outside $N(x)$, and for each take any cover $H_y$ of its residual link on $A-D$. Then for every subfamily $V$ of at most $r$ such owners,
$$
                    \left|\bigcup_{y\in V} H_y-\{v\}\right|\ge |V|.
$$
Consequently each such subfamily can be matched simultaneously even avoiding $v$. This holds separately for each endpoint. It does not assert one matching avoiding both. In particular **no unused owner has a singleton cover at either endpoint** on the remaining base. An empty link is ruled out by (5) applied after adjoining that owner to $U$. A nonempty link covered by $v$ makes its owner adjacent to $v$, hence nonadjacent to $x$ by the cleared cut. It could therefore be used immediately, since all owners are in the safe $T$.

## 4. A common residual edge across every outsider test

One can also obtain a restriction **before** any run. Assume $rL\le h$. Take any family of pairwise disjoint owner groups $Y_j\subseteq T'$ with $1\le |Y_j|\le r$. For each take a cover $A_j\subseteq A$ of its links with $|A_j|=|Y_j|$. Mark every point of $A_j$ adjacent to all owners of $Y_j$ and let $F$ be the union of the marks. Then
$$
        E(J_x[A-F])\ne\varnothing\quad(x\in X'),\qquad
                   |A-F|\ge 2|X'|/C.                              \tag{7}
$$
Indeed if the marked neighbours of $x$ cover its link, choose one witnessing group per such neighbour, without repeating groups. Their union $Y$ has size at most $rL$ and is anticomplete to $x$, since each group shares a base neighbour with $x$. The union of their covers costs at most $|Y|$ and covers $J_x[A]$ too, contrary to (5). Counting contacts proves the second inequality. This works for arbitrary simultaneous choices of the groups and their covers. The edge itself may depend on the outsider.

As a check, for $p=2$ every remaining owner has a nonempty link covered by one point. For $h\ge2$ no two of these chosen centres coincide by (5). Use singleton groups in (7) to get $|A|-|T'|\ge2|X'|/C$. With $h=L=\lceil c\log C\rceil$ for a sufficiently large constant $c$, this recovers the width-two order of magnitude: if $m$ is below a sufficiently small constant times $C/\log^2 C$, (1)–(2) leave $\Omega(C^2/\log C)$ candidates, whereas $|A|-|T'|\le d+O(m\log C)$. This is impossible for $d=o(C/\log C)$.

## 5. Why the common exceptions matter

For $q\ge1$ take base vertices $z,z'$ and $a_i,b_i$ for $1\le i\le q$. Put edges $zz',za_i,a_ib_i$ on the base. In the independent exterior take $t$ seeing $z,z'$ and all $a_i$, and $x_i$ seeing $a_i,b_i$. Every edge has a triangle tip and there is no four-clique. The base has size $C=2q+2$ and is maximum: the triangle on $t,z,z'$ and the $q$ triangles on $x_i,a_i,b_i$ partition the graph.

Start with $B=S-\{z\}$, $T=\{t\}$. Every $x_i$ individually enters with the balanced exchange of $a_i$ for $t$. No two such plans can be combined on that base at zero further cost: the two different omissions pay for the same owner only once. The ordinary cap forces this since $|B|=C-1$. For the weights of Section 2, $B+t$ is optimal, as all candidates require distinct omissions and $t$ is free there. The common exception removes precisely the shared owner. This below-order example concerns arbitrary balanced exchanges, not prescribed perfect pairings or the near-maximum hypothesis.

The open step is to exclude the strict local costs in (6), or exploit the residual edges in (7) when the links have larger matching number. The proof does not establish a growing-width allocation or an order gain. [Checks](uniform_exchanges.py) test the weighted inequality, interference charge, arbitrary legal continuations and common exceptions. These are paper results.
