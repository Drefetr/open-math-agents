# Combining adaptive exchanges at arbitrary width

[FreeExchanges](FreeExchanges.md) allowed one free choice at each matched point. Here choices may force other choices, and the dependencies themselves may be chosen separately for every outsider. The key is that the base constraints on switched sets are closed under union. We charge only conflicts between one outsider and the representatives newly brought in by another.

The resulting test has no width restriction. If a narrow residual link description does not give a large assignment, almost every outsider must either need a large exchange or encounter a genuine conflict in **every** small exchange plan. We separate these alternatives by paths with actual triangle and bare-edge witnesses.

## 1. A common pairing

Use the [cleared cut](ExteriorContacts.md#1-one-clearing) with exact safe maximum $S$ of size $C$, exterior $O$, and $J_x=G[N(x)\cap S]$. Original safety forbids bare edges and triangles. Every mixed forbidden set has two points in $S$. In particular two exterior points sharing a base neighbour are nonadjacent.

Fix any originally safe $T\subseteq O$, $d=C-|T|$, and integer $p\ge2$. Greedily assign $p$ edges of $J_t$ to one new $t\in T$ at a time, keeping all assigned edges vertex-disjoint. At a maximal stage let $P$ be the $m$ assigned owners and $Q$ their $2pm$ endpoints. Write $T_0=T-P$ and $S_0=S-Q$. The residual links $J_t[S_0]$ for $t\in T_0$ have matching number below $p$.

Choose **any** vertex cover $H_t$ of each residual link consisting of its nonisolated points. For example, the endpoints of a maximal matching cost at most $2(p-1)$. For $U\subseteq T_0$,
$$
                   |U|\le |Q|+\left|\bigcup_{t\in U}H_t\right|.
$$
Indeed $U$ can accompany the part of $S_0$ outside the union. Adding $|Q|$ universal dummy partners and using Hall gives distinct real pairs $(i,t_i)$ indexed by $B\subseteq S_0$, with $i\in H_{t_i}$ and
$$
        s=C-|B|\le d+(2p+1)m.                                      \tag{1}
$$
Fix the pairs. They need only satisfy this size bound, have distinct endpoints, and be actual edges. No subsequent step requires retaining the preliminary covers.

## 2. Individual plans, common insertion

For $W\subseteq B$ let $T_W=\{t_i:i\in W\}$ and $R(W)=(B-W)\cup T_W$. A plan for an outsider $x\in O-T$ is any $W$ with $R(W)+x$ safe, where $+x$ means adjoining the point. Equivalently,

1. $W$ covers $J_x[B]$,
2. for every $i\in W$, $W$ covers $J_{t_i}[B]$,
3. $T_W+x$ is originally safe.

The last condition uses actual exterior bare contacts and triangles with $x$. It does not forbid all adjacencies. These tests exhaust the conflicts by the cleared cut. Let $b(x)$ be the minimum $|W|$ of a plan, or infinity if none exists.

**Theorem.** On any candidate set $X\subseteq O-T$ of size $N>0$ with finite plans, choose them independently of each other. Write
$$
       c_x=\left|\{y\in X-\{x\}:N(y)\cap T_{W_x}\ne\varnothing\}\right|.
$$
Then
$$
  \boxed{\quad N^2\le s\left(N+2e(G[X])+2\sum_{x\in X}c_x\right).\quad}     \tag{2}
$$
In particular for every integer $h\ge0$,
$$
      |\{x\in O-T:b(x)\le h\}|\le s(1+C+2Ch).                     \tag{3}
$$

Keep original candidate edges and join each $x$ to the $c_x$ other points indicated. For any independent set $I$ in this auxiliary graph, switch $W=\bigcup_{x\in I}W_x$. Conditions 1 and 2 persist because enlarging a cover preserves its coverage, and every switched index was switched in at least one individual plan. For each $x\in I$ every new representative outside its own plan is nonadjacent to $x$. Thus no new exterior conflict uses $x$ and the switched representatives. No conflict uses two members of $I$ since $I$ is independent. This gives a safe set of size $|B|+|I|$, so $|I|\le s$. The random ordering bound proves (2). Use minimum plans, $c_x\le C b(x)$ and maximum degree at most $C$ to obtain (3).

At width two choose star centres as initial covers. Switching the neighbours of $x$ in $B$ gives a plan because no corresponding representative sees $x$. Summing $b(x)\le |N(x)\cap B|$ gives $\sum b(x)\le C^2$ and recovers the bound of FreeExchanges.

## 3. What survives at Ramsey order

Suppose $n>M(C)$ at the least failing cap with $n-|O|=O(C^{1+g})$, $g<1$. One can take an intrinsic maximum of $O$, of deficit $O(C^{(1+g)/2}\sqrt{\log C})$ by [smaller-cap comparison](FreeExchanges.md#2-at-first-failure-order). For any $T$ and $h\ge1$, a positive fraction of outsiders having plans of size at most $h$ gives
$$
               d+(2p+1)m=\Omega(C/(h\log C)).                    \tag{4}
$$
Indeed $|O-T|=\Omega(C^2/\log C)$. For instance if $ph(d+1)\log C=o(C)$, this gives $m/(d+1)\to\infty$ and a simultaneous omission bill of $p$ per owner on that same $T$. This allows growing $p$.

Conversely if $(d+(2p+1)m)h\log C=o(C)$, all but $o(n)$ outsiders resist **every** plan of size at most $h$ on this pairing. Plans can use different covers, different starting sets and different directions of propagation. The exceptional set may depend on the pairing.

### Exact reachability description

On $B$, for each $i$ pick a cover $D_i$ of $J_{t_i}[B]$ and direct $i$ to each of its members other than itself. For a cover $A$ of $J_x[B]$ let $W$ be all points reachable from $A$, including $A$ itself. Then
$$
       b(x)=\min_{A,(D_i)}\{|W|:T_W+x\text{ safe}\}.              \tag{5}
$$
Reachability enforces the first two conditions. Conversely from an actual plan take $A$ inside it and for its switched indices choose covers inside the plan, as allowed by conditions 1 and 2. The closure stays inside it, preserving exterior safety. The covers in this exact minimum can be inclusion-minimal but need not be minimum-cardinality covers.

For a usable necessary obstruction, take **any** system of covers $D_i$ of size at most $2(p-1)$, and assume each single-index reachable set has size at most $L$. Put $F_x=J_x[B]$. Introduce a Boolean variable for membership in $A$ at each vertex of $F_x$. Impose the following clauses.

* For each edge of $F_x$, at least one endpoint is selected.
* Forbid an index if a representative reachable from it makes an original bare edge with $x$.
* Forbid selecting $i,j$ together if some representatives reachable respectively from them form an original triangle with $x$. Allow $i=j$, giving a unit prohibition.

These are necessary and sufficient for a starting cover to have safe closure with $x$ for this system. Only vertices incident with edges of $F_x$ need be selected. Thus satisfiability gives $b(x)\le L|N(x)\cap B|$. The implication here does not charge all marked contacts as bare.

For clarity, suppose $sL\log^2 C=o(C)$. Then for all but $o(n)$ outsiders **every** such bounded-reach system gives an unsatisfiable formula. Indeed take $u\to\infty$ slowly enough that $sLu\log^2 C=o(C)$. All but $o(n)$ points have $|N(x)\cap B|\le u\log C$ by the $C^2$ incidence bound. Apply (3) once with $h=\lceil Lu\log C\rceil$. This allows even the system to depend on $x$, without a union bound. If no bounded-reach system exists the large-propagation alternative remains. At width two the centre covers give $L=1$ and no obstruction by disjointness of exterior neighbourhoods at a shared base point.

One consequence needs no satisfiability algorithm. Call an index clean for $x$ if none of its reachable representatives sees $x$. Selecting all clean indices incident with starting edges violates no prohibition. Thus an unsatisfiable test contains an actual triangle $xij$ whose **both** base endpoints have directed paths to representatives seeing $x$. Both paths have positive length since $x$ cannot see $t_i$ or $t_j$ by the cleared cut. They may merge. This is a necessary consequence only, since adjacency to a representative alone need not forbid it.

### Disjoint obstruction supports

Fix a bounded-reach system under $sL\log^2 C=o(C)$. One can find $\Omega(C/(L^2\log^3 C))$ independent outsiders with unsatisfiable subformulas whose supports in $B$ are pairwise disjoint. For each outsider include all nonisolated indices of its starting graph and all their reachable indices, in the restricted test, so the support contains every represented exterior witness.

Indeed restrict to candidates with at most $a\log C$ base neighbours, leaving $\Omega(n)$ candidates for sufficiently large constant $a$. Repeatedly discard from the pairing all previously used supports. On remaining indices restrict each cover to the remaining indices, still covering the restricted link. Reach sets can only shrink. If $q$ indices have been discarded, (3) with slack $s+q$ bounds the number with satisfiable restricted formula by
$$
                (s+q)(1+C+2C\lceil La\log C\rceil).
$$
While $q\le c C/(L\log^2 C)$, this costs less than half the candidate supply for sufficiently small $c>0$. Exclude also earlier outsiders and their neighbours, costing at most $C+1$ per step. Choose a remaining outsider whose restricted formula fails, and reserve its support of size at most $La\log C$. A sufficiently small constant times the claimed number of steps fits both budgets. The unsatisfiable clauses of each restricted test persist as clauses of the original test because the edges and the witnessing paths used are retained. Only the supports of these subformulas, not necessarily the full original formulas, are disjoint.

## 4. A local obstruction at exact cap

Take four base points $a,b,j,k$ with edges $ab,jk$ and give each a private base leaf. For each point $i$ take an exterior representative $t_i$ seeing $i$ and its leaf. Also let $t_a,t_b$ see both $j,k$. A fifth exterior point $x$ sees $a,b,t_j,t_k$. There are no other edges.

The base of size eight is safe. Every mixed edge has a tip, and the only internal exterior edges are $xt_j,xt_k$, both bare. The graph is four-clique-free. The four private triangles partition all points except $x$. To exceed eight one would need $x$ and two points of each triangle. This forces $j,k$ because $t_j,t_k$ are excluded. Then $t_a,t_b$ are forbidden, forcing $a,b$, impossible with $x$. Hence the cap is exactly eight.

Pair the four named points with their representatives. These pairs arise by matching into covers of the original links. The links have matching number at most two. On this pairing $x$ needs $a$ or $b$ switched. Either switch requires $j$ or $k$ switched, both forbidden. No plan exists even with adaptive covers. Disjoint copies give arbitrarily many independent outsiders with disjoint certificates. This control is below Ramsey order, has large pairing slack, and concerns a specified pairing. It does not show that all pairings resist at the required order.

The remaining question is whether one can choose the pairing and exchange plans to avoid both long propagation and terminal conflicts on enough outsiders. The result does not force growing width or an order gain. [Checks](adaptive_exchanges.py) compare the plan minimum to direct safety, verify the closure test and combined insertions, and exercise the obstruction. These are paper proofs.
