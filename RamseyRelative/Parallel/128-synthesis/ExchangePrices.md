# Simultaneous exchanges with exact local prices

The two internal tips in [BankBicliques](BankBicliques.md) suffice for **actual exchanges**. In the direction from the owner to the target we can make arbitrary simultaneous substitutions with disjoint witnesses, after a small exclusion. A second exclusion makes every local insertion price exactly invariant under **all** those substitutions. In particular the exterior points at which a target occurs in some minimum cover must be common neighbours of **every** available substitute.

## 1. Finite statement

Use one four-clique-free graph of safe rank $C$. All forbidden bare edges and triangles are frozen in the graph. For safe $F$ write $d_F=C-|F|$ and let $c_F(X)$ be the minimum number of omissions from $F$ to admit a disjoint safe $X$. Assume that for every disjoint safe $V,E$ and every $Y\subseteq V$,
$$
                   c_E(Y)\le |Y|+d_V+d_E+H .                       \tag{1}
$$
Failure of this hypothesis is the net payment of [ProtectedPayment](ProtectedPayment.md). Use three disjoint safe banks $S,T,R$ and $D=d_S+d_T+d_R+H$.

First drop at most $4D$ points of $T$ to obtain $T^*$ on which the blockers of every $s\in S$ have a common point if nonempty. Indeed successively reserve two disjoint blockers of any owner while possible, deleting their points. After $l$ steps the owners used have size at most $l$ but cost at least $2l$ on $T$, so $l\le D$. Pair blockers in the link form a triangle-free graph, giving the common point at termination. This choice can use just $S,T$ and be used throughout.

A record $(s,t,u,v)$ consists of $s\in S$ and distinct $t,u,v\in T^*$ with triangles $stu,stv$. Thus $t$ is the unique centre for $s$. Its footprint is the four points. For a list $J$ of pairwise disjoint records write
$$
                F_J=(T^*-\{t_i:i\in J\})\cup\{s_i:i\in J\}.
$$
Use positive integers $q,A$. There exist exclusions $Z\subseteq S\cup T^*$ and $B$ outside the three banks satisfying
$$
       |Z|\le 90D+100qAD,\qquad |B|\le 20qD(C+1) .                 \tag{2}
$$
For **every** disjoint list avoiding $Z$ the following hold.

1. $F_J$ is safe, with exactly the deficit of $T^*$. The exclusion $Z$ only disallows records. It does not remove points from $T^*$.
2. For every safe $X$ of at most $q$ exterior points outside $B$, each with at most $A$ neighbours in $S\cup T^*$ and with $N(X)\cap Z=\varnothing$,
$$
                             c_{F_J}(X)=c_{T^*}(X).                 \tag{3}
$$
Here exterior means outside the three original banks. The list may be chosen after $X$, with arbitrary choices of tips. There is no bound on the length of $J$.

## 2. Why simultaneous safety follows

A bad pair consists of disjoint records $i,j$ and a point $w\in T^*-\{t_i,t_j\}$ forming a triangle with $s_i,s_j$. Allow $w$ to be one of their tips. Take a maximal packing of such pairs, disjoint including the extra points. For $m$ pairs insert their $2m$ owners into $T^*$. Each owner costs at least one on its own triple, and at cost one the omitted point must be its target. Hence each pair costs at least three on its reserved points, since $w$ must go too. By (1),
$$
                  3m\le 2m+d_S+d_{T^*}+H\le 2m+5D .
$$
Exclude all reserved points, at most $45D$. No bad pair remains. In any simultaneous substitution, a conflict with one inserted point lost its centre, and a conflict with two would be a bad pair. Three inserted points are safe inside $S$. This proves the first assertion even with fewer exclusions than (2).

The second tip is material here. If each owner had just one witness pair sharing an end with the extra-point requirement, that end could be omitted at unit cost.

## 3. From a bounded error to exact equality

For any such safe output $F$ and any safe exterior $X$, (1) gives
$$
                      |c_F(X)-c_R(X)|\le d_F+d_R+H .
$$
Indeed insert $X$ into $R$ at minimum cost and use the result as $V$ against $F$. Its deficit is $d_R+c_R(X)-|X|$. Reverse the roles for the other direction. Thus
$$
                   |c_{F_J}(X)-c_{T^*}(X)|\le 10D                 \tag{4}
$$
even for arbitrarily large safe $X$.

Greedily take violations of (3) subject to the current exclusions, starting with the safety exclusions and $B$ empty. Shorten each violating list by dropping all records whose source and target are both outside $N(X)$. This preserves the discrepancy because the singleton and pair blockers use only neighbours of $X$, including the one-point omissions forced by triangles with two members of $X$. At most $qA$ records remain. Add their footprints and all bank contacts in $S\cup T^*$ of this group to $Z$, at most $5qA$ points. Add the exterior part of the closed neighbourhood of the group to $B$, at most $q(C+1)$ points since every neighbourhood is safe.

For any subcollection the combined records are disjoint and the combined candidates safe because the groups are mutually anticomplete. No other group's substitution changes a group's contacts, and the groups' contacts are disjoint. The two prices therefore both add over groups. Combine all positive discrepancies and separately all negative ones in (4). Each sign occurs at most $10D$ times by integrality. This proves (2) and (3).

## 4. What an essential target forces

Take a surviving singleton $x$. Call $t$ active at $x$ if it occurs in **some** minimum cover $P$ of the blockers of $x$ on $T^*$. For every available record with this target,
$$
       x\sim s,\qquad
       \exists z\in (T^*-P)\cap N(x)\cap N(s),\quad z\not\sim t .  \tag{5}
$$
Indeed $P-\{t\}$ is one short after substitution by (3). The uncovered blocker must use $s$. It cannot be a bare singleton since $x$ sees $t$ and $st$ is present. The other end $z$ cannot see $t$ by four-clique-freeness. This holds for **every** such cover. Thus the active exterior set of a substitutable target is independent, lying in the common neighbourhood of an edge. All substitutes for that target are themselves independent if there is even one active exterior point.

There is a simultaneous version. Use disjoint available records with targets in one minimum cover $P$ at $x$. For each independent subset of their sources, the corresponding sources admit distinct partners $z$ as in (5). Indeed apply (3) to each sublist of this subset. After omitting the unexchanged members of $P$, the only possible blockers are edges from the inserted sources to $T^*-P$ in the link of $x$. The cover number must be at least the number inserted. Taking all their partners gives Hall's condition. Independence of the sources matters because two adjacent sources could otherwise themselves form a blocker.

### Why groups matter

For any safe group $X$ in (3), if $t$ belongs to some minimum cover of its combined blockers, at least one member must see $s$. Otherwise that cover minus $t$ would suffice after exchange. This can catch an obstruction invisible at every singleton.

Indeed take just the union of the edges of triangles $stu,stv,xta,xab,ytc,ycb$. It is four-clique-free. On $T^*=\{t,u,v,a,b,c\}$ the individual blocker graphs of $x,y$ are paths $t,a,b$ and $t,c,b$. Neither minimum cover uses $t$. Replacing $t$ by $s$ keeps both singleton prices at one. But the combined square has minimum cover $\{t,b\}$, and after exchange just $b$ suffices. The two independent candidates together detect a price drop. This is a local control only.

### Bipartite exterior links, in both directions

Let $U$ be the exterior points passing the individual restrictions in (3), and take $q\ge2$. For **every** available record $s,t,u,v$ put
$$
       I=U\cap N(s)\cap N(t),\quad
       J_t=(U\cap N(t))-I,\qquad J_s=(U\cap N(s))-I .
$$
**All three sets are independent. Neither endpoint has a bare contact in $U$.** In particular both links on $U$ are bipartite, with the very same common shore $I$.

Indeed $I$ is independent by four-clique-freeness. If $x,y$ in $J_t$ were adjacent then they form a safe pair because $t$ tips their edge. Any omission set admitting this pair to $T^*$ must remove $t$. Exchanging $t$ for $s$ saves that omission since neither candidate sees $s$. This contradicts (3). The reverse argument starts on the exchanged bank and excludes edges inside $J_s$. A bare neighbour of either endpoint misses the other and gives the same strict saving for a singleton. This argument needs safe groups, since an adjacent pair would escape an independent-group test.

Equivalently, each exterior edge in the link of one endpoint has **exactly one** end seeing the other endpoint. On any connected component of that link the contacts of any available substitute must therefore be one of the two shores. Every odd cycle in either original link must meet the discarded region. This conclusion applies also when neither endpoint is active at any singleton.

## 5. Simultaneous scope at Ramsey order

Use $n>M(C)$ at the least failing cap, $0<\epsilon<1/2$, $H=\lfloor C^{1-\epsilon}\rfloor$. Put $\delta=\epsilon/20$, $r=q=\lfloor C^\delta\rfloor$, $A=\lceil C^{2\delta}\rceil$. Take $r$ successive disjoint intrinsic maxima as in [BankBicliques](BankBicliques.md), so deficits are $O(\sqrt{rC\log C})$ by smaller-cap comparison and [Ramsey growth](RankLoss.md). Use the finite theorem on every ordered pair with a third bank for comparison. Uniformly $D=O(C^{1-\epsilon+\delta})$.

A common exterior of size $n-o(n)$ satisfies (3) for **every** ordered pair and **every** safe group of at most $q$ of its members. Discard all banks, the points with more than $A/2$ contacts on some bank, and the sets $B$ and neighbours of $Z$ over all pairs. This costs
$$
            O(rC+rC^2/A+r^2qADC)=o(C^2/\log C).
$$
In particular the same exterior works even if the exchanges on different ordered pairs are chosen in response to different tests. No assertion combines substitutions from different source banks in one output.

To see that the records are present, for each unordered pair clean both directions and remove from each bank the cleaning losses and both sets of bank exclusions in (2). Each resulting deficit is $O(qAD)$. Keep the arcs whose owners have at least two surviving pair blockers. They have available records on the original one-directional $T^*$, with both tips outside its exclusions. By [the flexible nomination argument](BankBicliques.md#2-forcing-two-internal-tips), all but $O(C(A+2)^2 qAD)$ of the common exterior per pair have such an arc with both ends in their respective blockers. In fact **every** blocker on either side must touch an available arc to the other side inside the candidate's neighbourhood, up to the same order of exceptions. Discard neighbours of all bank losses at cost $O(CqAD)$, so the original blockers are unchanged. Points with no blocker on a side cost $O(CqAD)$ since any independent group of them can join that side. Choose a violating blocker whenever possible on the first side and the full blocker support on the second, and run the same test in reverse. If no arc joins them, greedy selection loses at most $1+C+(A+2)C$ candidates per choice and the flexible nomination bound applies on the reduced banks. The sum over $r^2$ pairs is still $o(n)$ since $2\delta+3(2\delta)+\delta+\delta<\epsilon$.

Consequently almost every exterior point simultaneously sees actual swappable edges on every bank pair. All endpoints of all those edges have bipartite links and no bare neighbours on this same common exterior.

**A common cover on each bank.** Shrink the common exterior to these simultaneous successes and call it $U$. In each original bank $S$, let $G_S$ consist of the points with bipartite links on $U$ and no bare contact to $U$. Then for every $x\in U$, the single set $G_S\cap N(x)$ covers all its blockers on $S$. In particular there are no bare contacts at all between $S$ and $U$, and no edge inside $S-G_S$ has a tip in $U$. More quantitatively,
$$
         C|G_S|\ \ge\ \sum_{x\in U}|G_S\cap N(x)|\ \ge\ \sum_{x\in U} c_S(x).
$$
In fact the bipartitions give
$$
                        |G_S|=\Omega(C/\log\log C).
$$
Here is a direct sampling proof. Take any pool of $N\ge |U|/2$ candidates having covers of size at most $b=\lfloor(\log C)/(3\log\log C)\rfloor$ inside $G_S\cap N(x)$. Pad each cover to $b$ with private labels. At each actual label choose one of its two link shores uniformly and independently. Independently colour all labels uniformly with $a=\lceil K\log C\rceil$ colours. Private labels have independent fair acceptance bits. Retain a candidate if accepted at every label (on the chosen shore at real labels) and monochromatic, placing it in that colour. Its probability is $p=2^{-b}a^{1-b}$. Adjacent candidates sharing a real label cannot both survive. For other adjacent pairs the probability of surviving together in one colour is $p^2/a$.

In the disjoint union of the induced graphs in the bins, the expected order is $pN$ and twice the expected edge count is at most $p^2 NC/a$. The random-order independent set bound and Cauchy–Schwarz give expected independence number at least $pN/(1+pC/a)$. But an independent group in one bin can join $S$ after omitting all real labels of its colour. Summing gives at most $|G_S|+a d_S\le C+o(C)$. Since $pC/a\to\infty$, the lower bound is at least $aN/(2C)$, impossible for sufficiently large fixed $K$. Thus over half the exterior requires more than $b$ good labels, proving the displayed estimate by incidence counting. This bounds cover size **restricted to** $G_S$, not the unrestricted minimum.

The graph on which (3) holds is the one-directional cleaned bank, **before** the extra exclusions. A point belonging to a blocker need not be active in a minimum cover. Even for an active target the alternative partner in (5) can exist. These are the remaining limitations of the argument. No order gain or contradiction follows here.

[Finite regressions](exchange_prices.py) include the two-tip charge, its one-tip failure, and a price-preserving exchange with a genuine replacement partner.
