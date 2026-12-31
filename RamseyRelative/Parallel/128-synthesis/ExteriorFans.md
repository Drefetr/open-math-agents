# Exterior blockers or simultaneous matchings with private triangle tips

[WholeBlockers](WholeBlockers.md) allows a comparison set to retain partners from a prescribed maximum. What prevents us from avoiding that maximum entirely? We give a smaller-cap reduction which tests **many edges at once**. If it cannot pay, even an adversarial greedy allocation yields polynomially many almost-perfect matchings of different edges, with polynomially many private exterior tips per edge across the entire allocation.

## 1. A finite sampling test

Let $G$ be four-clique-free of safe cap $C$, order $n>M(C)$ at the least failing cap. Safety excludes original triangles and bare edges. $M(d)$ is the maximum order of a triangle-free graph with independence number at most $d$. Fix a safe maximum $S$, a set $L\subseteq S$, and an exterior veto $Y\subseteq V(G)-S$. Write $O=V(G)-(S\cup Y)$.

Suppose for each $i\in L$ there is a set $Q_i\subseteq O$ of size at most $b$ meeting every $B\subseteq O$ for which $\{i\}\cup B$ is an original conflict. These are exactly bare contacts and pairs making a triangle with $i$. For example, matching number below $r$ in each such list gives $b=2(r-1)$ by maximal matching. Set $B_0=C+|Y|$.

For $1\le u\le C$,
$$
 B_0+bu<n-M(C-u)\quad\Longrightarrow\quad
 \alpha(G[L])<u,\qquad \Delta(G[L])<u.                         \tag{1}
$$
Indeed delete $S,Y$ and the covers of $u$ independent owners. Every intrinsic safe selection remaining can take back all those owners, contradicting smaller-cap comparison. Intrinsic safety implies original safety because original bare edges remain bare. The degree conclusion uses triangle-freeness of $G[S]$.

Now take any $P\subseteq L$ of size $p$, and veto further points $Z\subseteq O$. For each edge $e$ in $G[P]$ write $D_e$ for its common neighbours in $O-Z$. Let $J$ be any graph on $P$ of maximum degree at most $D$, with
$$
                   |D_e|\le R\quad(e\in E(G[P])-E(J)).
$$
Think of $J$ as pairs we refuse to pay for, including previously assigned edges. For $1\le d$, $2d\le p$, $2(2d-1)D\le p-1$, we have
$$
\boxed{\quad n-M(C-d)\ \le\
 B_0+|Z|+bd+
 2\frac{\binom{2d}{2}}{\binom p2}
 \sum_{e\in E(G[P])-E(J)} |D_e|.\quad}                           \tag{2}
$$
The final term is at most $4Rud^2/(p-1)$ under (1).

Sample $2d$ points uniformly without replacement. The expected number of sampled $J$-edges is at most $d(2d-1)D/(p-1)\le d/2$. With probability at least half there are at most $d$ such edges. Conditional on this event, the expected sum of tip counts on the other sampled edges is at most twice the unconditional expectation, exactly the allowance in (2). Choose a sample within this bill. Drop one endpoint per sampled $J$-edge and trim to $d$ owners $A$. Delete $S,Y,Z$, the covers of $A$, and all remaining tips of edges inside $A$. Every intrinsic safe selection left can take back $A$. Conflicts with one owner meet its cover, those with two owners lose their tip, and $S$ itself is safe. This proves (2). The simplified bound follows from $|E(G[P])|\le pu/2$.

The sampling matters. Charging all neighbours of each chosen owner would give a term of order $Rud$ even when $d/p$ is small.

## 2. Private tips in many rounds

Assume $|L|=\Omega(C)$, $B_0=O(C^{1+2h})$, $b=O(C^{1/2+h})$, for fixed $0\le h<1/2$. Choose positive $\rho,\sigma$ with
$$
 \max(\rho,\sigma)<1/2-h,\qquad 3\rho+\sigma<1 .
$$
Put $q=\lfloor C^\rho\rfloor$, $R=\lfloor C^\sigma\rfloor$.

**Theorem.** Run $q$ rounds on $G[L]$. In each round greedily build a matching using no edge from an earlier round. For each new edge reserve any $R$ common neighbours from $O$ unused anywhere before. Stop the round only when no such edge can be added. Every round leaves $o(C)$ unmatched vertices, uniformly in all these choices. In particular all but $o(C)$ owners in $L$ have $(1-o(1))q$ distinct assigned partners each. All $R$-sets are disjoint across edges and rounds.

By disjoint union $n-M(C-j)>M(j)$. Using [Ramsey growth](RankLoss.md#1-the-price-through-a-vertex), (1) applies with $u=\lceil C^{1/2+h+\epsilon}\rceil$ for small fixed $\epsilon>0$ with $\sigma+1/2+h+\epsilon<1$. If some round leaves $p\ge cC$ unmatched for fixed $c>0$, take those points as $P$, all tips used so far as $Z$, and all previous matching edges on $P$ as $J$. Then $|Z|\le CqR/2$, $D=q$ suffices and every remaining edge has fewer than $R$ fresh tips. Take $d=\lfloor(p-1)/(4q)\rfloor$. In (2),
$$
 B_0+|Z|+bd+4Rud^2/(p-1)=o(d^2/\log C)
$$
since $d=\Theta_c(C^{1-\rho})$, $1+2h<2-2\rho$, $1+\rho+\sigma<2-2\rho$ and $Ru=o(C/\log C)$. This contradicts $M(d)=\Omega(d^2/\log C)$. Summing unmatched counts over rounds and averaging gives the owner conclusion.

There is a separate stronger degree conclusion without private reservation. In $G[L]$ keep edges with at least $R$ tips in $O$. All but $o(C)$ vertices have degree greater than $C^\rho$ for **any** $\max(\rho,\sigma)<1/2-h$. Indeed apply (2) on the low-degree vertices with these retained edges as $J$, $D=\lceil C^\rho\rceil$, $Z=\varnothing$. The restriction $3\rho+\sigma<1$ came only from the cost of used tips.

## 3. Application to a prescribed maximum

Fix $W\subseteq S$ of size at least $\eta C$ for fixed $\eta>0$. Choose positive $\alpha,\beta$ with $\alpha+\beta<1/2$. Write $a=\lfloor C^\alpha\rfloor$, $t=\lfloor C^\beta\rfloor$. Choose any $\alpha+\beta<h<1/2$. We obtain at least one of the following.

* The records of [WholeBlockers, Section 1](WholeBlockers.md#1-result) with $a$ independent owners in $W$, $t$ records per owner and **$T\cap S=\varnothing$**. All first conflicts have the same type, bare or two-outsider. The comparison deficit is $O(\sqrt{Cat\log C})$.
* On $L\subseteq W$ missing only $o(C)$ points of $W$, both conclusions of Section 2 hold, with the same initial veto for every allowable exponent pair. In particular even for very small positive $\alpha,\beta$ this forces polynomially many almost-perfect matchings with globally private tips.

To see this, choose $2\beta<\lambda<2h-2\alpha$ and $1-2h<\delta<1-2\alpha-\lambda$. Repeat the separated group construction of [WholeBlockers, Section 3](WholeBlockers.md#3-building-separated-groups) with $m=\lceil4a^2\rceil$, $r=\lceil C^\lambda\rceil$, testing **only** blockers wholly outside $S$. Initially veto outsiders with more than $C^\delta$ neighbours on $S$, costing at most $C^{2-\delta}$ since every neighbourhood is safe. After each group remove its owner and all base neighbours of its blockers from consideration as owners. Veto its outside points and the outside neighbours of its owner and blockers. Thus we lose $O(mrC^\delta)=o(C)$ potential owners and the exterior veto has size at most $C^{2-\delta}+O(mrC)=O(C^{1+2h})$.

If a stage fails, the remaining owners satisfy Section 1 with $b=2(r-1)=O(C^{1/2+h})$ since $\lambda<2h<1/2+h$. This gives the second outcome. Otherwise [Sections 4–5 there](WholeBlockers.md#4-selecting-records-with-no-shared-resources) apply unchanged. They need $r/3\ge(16t+1)^2$, separation and $at=o(C/\log C)$, all valid here. No retained partner is used.

## 4. Putting several entire demands on one comparison set

Take any round and any $m$ of its pairs. For positive integers $f,g$ with
$$
                   m\ge f+f^2g,\qquad R\ge g+fg^2,
$$
we can simultaneously take $g$ reserved tips from each of $f$ pairs in a single originally safe set.

Greedily add $g$ tips from a new pair having no contacts from those tips to any previously taken tip. The tips within one pair are independent by four-clique exclusion. If this stops at $0<j<f$ pairs, each remaining pair has at least $R-g+1$ tips seeing one of the $jg$ chosen vertices. For each such pair some chosen vertex therefore sees at least $g$ of its tips. Assign the pair to that vertex. Since $m-j\ge fjg$, one chosen vertex gets at least $f$ pairs. Discard the greedy selection and take the required tips in this one neighbourhood, which is safe. Their reservations are disjoint.

For $fg=o(C/\log C)$ extend these $fg$ tips to an originally safe $T$ disjoint from $S$ of deficit $O(\sqrt{Cfg\log C})$. Delete $S$ and the closed neighbourhood of the tips, then use smaller-cap comparison as in [WholeBlockers](WholeBlockers.md#5-completing-the-comparison-set). For any subset $A$ of the $2f$ endpoints, safety of $(T-D)\cup A$ requires
$$
                 |D\cap T|\ge g\,|\{e:e\text{ is a chosen pair},\ e\subseteq A\}|.
$$
For instance $f=g=\lfloor C^\xi\rfloor$ works for every $0<3\xi<\sigma$, even requiring an **induced matching** on the chosen endpoints. Before applying the selection argument, greedily thin the round to an induced matching. Each choice rules out at most $2u+1$ edges of the round by (1), leaving a supply of $\Omega(C/u)$ pairs, enough since $3\xi<\sigma<1/2-h-\epsilon$ with the choice in Section 2.

This gives a common comparison in the second outcome as well. Here the charge requires **both** endpoints. Returning one endpoint from each pair evades this particular charge. Neither outcome proves an order gain. The [checks](exterior_fans.py) exercise sampling, returns, reservation and simultaneous selection. This is a paper proof.
