# Simultaneous restoration on both sides of an erasure

[ExchangeRadius](ExchangeRadius.md) counted points missing from successive witnesses. Here all the omitted neighbours of one endpoint can be tested together. For a large induced matching of actual erasure edges we obtain a linear supply of disjoint blockers at **both ends**, tested against the **same** erasure witness. The two sides compete for its points. We give a packing test for that competition, including between different witnesses.

There is a second option at the cost of rank. One common deletion followed by smaller-cap comparison supplies disjoint near-maxima that work in every assignment of the requests. An arbitrary matrix of requests up to linear row and column sums can then be met with whole, physically disjoint conflicts. In particular the total number of records can be a positive fraction of the order.

## 1. A fixed witness and the missing points

Use a four-clique-free graph $G$ of safe cap $C$. All conflicts below are original bare edges and triangles. Let $xy$ be an edge with an erasure witness $W$, a safe $(C+1)$-set after erasing $xy$. Put $R=W-\{x,y\}$. Both $R+x$ and $R+y$ are originally safe maxima, since the only original conflicts in $W$ contain $xy$.

Take any $P_x\subseteq N(x)-N[y]$. Write $U=P_x-R$. In $R\cup U$ each conflict uses a point of $U$ and a point of $R-N(x)$, since $R$ and $N(x)$ are safe. Project each conflict to **any** such pair. Then
$$
          \boxed{\ \text{there is a matching from all of }U
                         \text{ into }R-N(x).\ }                    \tag{1}
$$
Indeed for $A\subseteq U$, drop its projected neighbours from $R+y$ and adjoin $A$. Conflicts with $y$ cannot use $A$, and any other new conflict would have lost its projected point. Hall follows by the cap. For general $P_x\subseteq N(x)-\{y\}$ the same proof on $R$ gives at most one unmatched point, with no privacy hypothesis. Both statements hold also with $x,y$ reversed. The gain of one in (1) comes from keeping the opposite endpoint.

More precisely for arbitrary $P_x\subseteq N(x)$ and **any** originally safe $T$ of deficit $d=C-|T|$, project conflicts of $T\cup P_x$ from $P_x-T$ to $T-N(x)$. Every subset on the left has at least its order minus $d$ projected neighbours. The same deletion proof gives this [local matching](FullStarts.md#1-a-local-matching-on-each-occurrence). The erasure argument needs $T=R$ for a common terminal set, with $y$ added back only for the proof.

### A price for competition at one core

Let $U=P_x-R$ and $V=P_y-R$, with private pools on both sides. Keep the two projection graphs in (1), and let $M$ be their union on $(U\cup V,R)$. For each original conflict in $U\cup V\cup R$ meeting both $U$ and $V$, choose any one pair across $U,V$ in that conflict, forming $J$. Simultaneously for all projections,
$$
              \boxed{\quad |U|+|V|-\nu(M)\le 1+\nu(J).\quad}           \tag{1a}
$$
In fact this holds on every $A\subseteq U,B\subseteq V$ replacing the sizes by $|A|,|B|$ and restricting to those rows, keeping all terminals. Remove minimum covers of both projected graphs. The remainder is safe. Single-side conflicts were covered by $M$, and conflicts using both sides by $J$. Since $|R|=C-1$, the bipartite matching theorem gives (1a). One can reproject from scratch on each restriction. For a general common safe core of deficit $d$, the same proof replaces one by $d$. Thus a shortage of distinct terminals forces a matching of actual cross contacts even when their supporting tips lie in the core.

Here is a sharp control for every $k\ge1$. Use $xy$, the edges $xu_i,yv_i,u_i z_i,v_i z_i$ for $1\le i\le k$, and $u_i v_j$ for $i\ne j$ and $i\ne1$. There are no other edges. The graph is triangle-free. Its cap is $k+1$. An independent set using a root takes at most one root and at most one other point per index. Without roots, taking both $u_i,v_i$ at one index is possible, but doubling two indices is impossible because at least one of their $u$ points has index different from one and sees the other index’s $v$ point. The set of all $z_i$ and one root attains the cap. Erasing $xy$ gives a witness consisting of both roots and all $z_i$.

For the two singleton-blocker pools, both matchings in (1) are perfect onto the same $k$ terminals. The combined shortage is $k$. The cross graph has matching number $k-1$ since $u_1$ is isolated and $u_i v_{i-1}$ works for $2\le i\le k$. Thus (1a) is tight even for unbounded shortage. This family has only linear order in its cap and cannot itself be a first failure.

### Moving three-part triangles onto terminals

For a triangle $uvz$ with $u\in U,v\in V,z\in R$, there are three possibilities. Charge $uv$ in $J$, or put just $uz$ or just $vz$ into $M$. This works independently on every triangle in the same cover proof. The extra terminal edges need not satisfy the non-neighbour condition of (1), so keep the two original matching graphs separately.

In particular fix the original projections in (1) and put **every** three-part triangle on a terminal. Let $k$ be the shortage of the enlarged $M$. Two conclusions hold together.

* The original conflicts wholly in $U\cup V$ have transversal number at least $k-1$. Indeed any transversal together with a minimum cover of the enlarged $M$ leaves a safe set. This forces at least $(k-1)/3$ vertex-disjoint whole conflicts there, by taking a maximal packing. Each conflict meets both shores and gives a four-cycle through $xy$. No tip in $R$ is needed to certify these cross conflicts.
* The original two full matchings of (1) share at least $k$ terminals. Otherwise keeping one edge per used terminal would beat the enlarged matching number. Hence there are at least $k$ internally disjoint five-cycles $x,u,z,v,y,x$ through $xy$, each with only one possible chord $uv$, since $z$ sees neither root. No disjointness between the four-cycle and five-cycle families is required.

One can even arrange the transfer to make the shortage as large as possible. For $A\subseteq U\cup V$ let $D(A)$ be the union of its original projected neighbours and all $z\in R$ in a three-part triangle whose two pool points both lie in $A$. The largest possible shortage equals
$$
                \max_{A\subseteq U\cup V} (|A|-|D(A)|).
$$
Hall deficiency gives the upper bound. Fix a maximizing $A$ and orient each flexible triangle away from $A$ whenever possible, attaining the bound. This chooses one common assignment before applying the two conclusions. In the control above there are no flexible triangles.

There is a fully adaptive version. For each mixed conflict $F$ prescribe the allowed pool and terminal ends independently. For single-side conflicts use all its pool points and all its core points outside the relevant root neighbourhood. For three-part triangles use both pool points and their one core point. For a proposed $A$ take the family of allowed terminal sets of just those conflicts whose allowed pool points are all in $A$. Write $t(A)$ for its transversal number. Then the maximum shortage over **all** projections is
$$
                    max_A (|A|-t(A)).
$$
Indeed every projected neighbourhood of $A$ hits that family. Conversely, for a maximizing $A$ project away from it when possible and otherwise onto a minimum transversal. This retains the full single-side matchings. For this choice the internal transversal conclusion even holds inside $A$ itself, by restoring $A$ after dropping the chosen terminals and a cover of its internal conflicts. The two cycle families can also be confined to $A$ on the pool side by restricting (1) to $A$.

### Forcing whole records

Suppose $P_x$ consists of $r$ disjoint blockers of $x$, meaning sets of size one or two completing an original conflict at $x$. A record uses one conflict in $T\cup P_x$ meeting $P_x-T$ and retains the whole assigned blocker of each of its points in $P_x$. The resource set consists of those whole blockers and the rest of the conflict. It has at most five points. Indeed $P_x$ is safe and a conflict contains at most two of its points. The root $x$ is not a resource when $x\notin T$. Each record includes a path $x,u,v$ with $u\in P_x-T$ and $v\in T-N(x)$.

The following counts refer to the minimum size of a set meeting every resource set.

* At $T=R$ with the private pool of (1), the count is at least $(|P_x-R|)/2\ge r/2$. Every blocker misses a point since $R+x$ is safe.
* At arbitrary $T$ outside the roots, it is at least $(|P_x-T|-d)/2$. When $T$ avoids $P_x$ entirely, the sharper lower bound is $r-d$ if one uses just one designated point per blocker to make the conflicts, retaining the whole blockers as before.

For the first two bounds enlarge any hitting set on pool points by adding their blocker partners. Its size at most doubles. It meets every original mixed conflict, so removing it permits the union, with $y$ restored in the first case. The cap gives the bounds. For the last claim transfer any hit on a blocker to its designated point, without increasing cost, then restore just the designated points. These proofs do not infer disjoint triples from a matching of projected edges.

## 2. A linear supply at both endpoints

Assume now the [maximum-order choice with both tie-breaks](DistanceRecovery.md#1-which-extremizer) at a sufficiently large least failing cap. Thus $n>M(C)$, $n=\Theta(C^2/\log C)$, and every edge has an erasure witness. Fix a region $V_0$ of size at least $\eta n$ for any constant $\eta>0$.

For some $\lambda>0$ depending only on $\eta$, and all sufficiently small fixed $\kappa>0$, we can choose
$$
             m=\lfloor\kappa n/C\rfloor
$$
edges $x_i y_i$ of an induced matching in $V_0$. For **every** endpoint $x$ with mate $y$ there are $r=\lfloor\lambda C\rfloor$ disjoint blockers in $V_0\cap(N(x)-N[y])$. The resulting pools $P_x$ are disjoint over all $2m$ endpoints and avoid every endpoint. The choices work for any erasure witnesses subsequently assigned to the edges. Moreover we may reveal each witness just after selecting its edge and require all later pools and endpoints to avoid it.

**Proof.** In any remaining region of order at least $\eta n/2$, all but fewer than $\eta n/4$ vertices have at least $4\lambda C$ disjoint blockers in that region, for a sufficiently small fixed $\lambda$. Otherwise on a set $D$ of at least $\eta n/4$ failures, choose a maximal disjoint blocker list for each failure and keep the edges from its root to the points of the list within $D$. This graph has at most $8\lambda C|D|$ edges. It covers every original conflict in $D$, since at any root of that conflict its blocker meets the chosen list. Thus its independence number is at most $C$. This contradicts the average degree form of [Davies et al., Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5) for sufficiently small $\lambda$, using $|D|=\Omega_\eta(C^2/\log C)$. The graph is a subgraph of $G$, and independence in it ensures original safety.

Apply [TwoScales, (1)](TwoScales.md#1-statement) to find an edge among the good vertices with $o(C)$ common neighbours in the original graph. This use of the residual theorem also depends on the independence preprint. In the lists at both ends discard blockers containing the mate or any shared neighbour. At most $1+o(C)$ members per list are lost. The two remaining lists are disjoint from each other. Reserve $r$ per end. Before continuing exclude both closed neighbourhoods and, in the online version, the just revealed witness. At most $3(C+1)$ points per step are excluded, so the required density persists. This proves the assertion.

In particular on the core $R_i$ of each revealed witness, (1) produces a linear matching from **each** endpoint's omitted neighbours. For a later pool $P_x$ and earlier $R_i$ we have the stronger disjointness $P_x\cap R_i=\varnothing$ and can use the designated-point bound $r-1$. These latter paths end on the earlier witness but do not require that witness to contain the later root.

## 3. What stops the actual witnesses sharing the work?

For a row $x$ at edge $i$ allow columns $j\le i$ from the online construction. Column $j$ means $T=R_j$. Use the whole records of Section 1, with designated points for $j<i$. If some other endpoint belongs to $R_j$, exclude all endpoints from resources by a common veto as below. Let $b_{xj}$ be arbitrary nonnegative integer demands on these cells. Each unit needs one record, all resources disjoint globally. Write
$$
               a_{xj}=r/2\quad(j=i),\qquad
               a_{xj}=r-1\quad(j<i).
$$
Fix any forbidden set $F$ including the endpoints. Either the demands can be met avoiding $F$, or there is a nonempty set $D$ of requested cells and **one common set** $Z$ outside $F$ with
$$
 \begin{aligned}
        |Z|&\le10\left(\sum_{(x,j)\in D} b_{xj}-1\right),\\
        |(F\cup Z)\cap(P_x\cup R_j)|&\ge a_{xj}\qquad ((x,j)\in D).       \tag{2}
 \end{aligned}
$$
Moreover $F\cup Z$ hits every record of every cell of $D$. Apply the [alternating-list lemma](WitnessBundles.md#1-a-finite-disjointness-lemma) to the individual units with sets of size at most five after excluding offers meeting $F$. Group the failed units by cell, then apply the hitting bounds. No selections are changed in this argument.

For example let $b$ bound both the row sums and column sums, and $f$ bound $|F\cap(P_x\cup R_j)|$. If $f\le r/8$ and $b\le r/160$, failure forces
$$
         \max_{v\in Z}|\{j:\ v\in R_j,\ (x,j)\in D
                         \text{ for some }x\}|
                 \ \ge\ 3r/(80b)-1 .                                \tag{3}
$$
Indeed weight the second inequality in (2) by $b_{xj}$. Each $v\in Z$ costs at most $b$ through its unique pool and $b$ times the displayed multiplicity through columns. Compare with $3r/8$ times the demand in $D$. For $r\ge2$ this also forces $Z$ nonempty. Thus a failure at $b=o(C)$ needs growing reuse on the actual obstruction set. The bound permits that reuse. In particular no independence between different $W_j$ has been assumed.

## 4. Paying for disjoint replacement selections

Keep the same roots and pools, writing $I$ for the $2m$ endpoints. Choose $d=\lfloor\lambda C/8\rfloor$. Allow any common preliminary deletion $Y$ outside $N[I]$. The finite smaller-cap test is
$$
              |Y|+|N[I]|+(m-1)(C-d)< n-M(C-d-1).                   \tag{4}
$$
There is an $\epsilon>0$ depending only on $\eta$ such that (4) holds for every $|Y|\le\epsilon n$, by decreasing $\kappa$ if necessary. Indeed $|N[I]|\le2m(C+1)$ and the right side exceeds $M(d+1)=\Omega_\lambda(n)$ by disjoint union and [Ramsey growth](RankLoss.md).

Under (4) choose $m$ disjoint sets $T_j$ of size $C-d$ outside $Y\cup N[I]$, each intrinsically safe in the graph remaining at its step. Otherwise the actual remainder has order above $M(C-d-1)$ and cap at most $C-d-1$. Each $T_j$ stays safe in $G$. Any originally safe subset of $I$ can be added to any one of them. In particular each works simultaneously for **every** choice of one endpoint per edge. These selections need not be erasure witnesses.

Use now the **full** rectangular table with $2m$ rows and $m$ columns. The pools and columns are disjoint and each cell has hitting cost at least $r-d$ by Section 1. After seeing this entire table give any demands with row and column sums at most $b$ and any extra veto $F$ meeting each pool and column in at most $f$ points. Then
$$
           \boxed{\quad 2f+10b\le r-d
              \ \Longrightarrow\ \text{all demands can be met}.\quad}     \tag{5}
$$
In fact process units in any order. A previously selected record uses at most five points from its own pool and column together. Earlier units on the same row or column cost at most $10b$ points, strictly less when there is a current unit. All other units cost nothing in this cell. Thus some whole record survives. A crossing conflict uses at most two designated points from its row, and the assignment includes all their actual blockers. The terminal belongs to the same $T_j$ for all units in the column.

Taking $f=0$ and equal demand $\lfloor(r-d)/(20m)\rfloor$ everywhere gives $\Theta(\log C)$ records per cell and $\Theta(n)$ globally disjoint resource sets. Alternatively each row can send linear demand to just one column with two rows per column. Both assignments use the same preselected family, with different records allowed. Terminal sets can be made disjoint from a further arbitrary forbidden set of order $\epsilon n$ by including its part outside $N[I]$ in the preliminary deletion before selecting the columns.

## 5. Scope

The rank payment is explicit. The disjoint family replaces the overlapping cores of size $C-1$ by sets of size $C-d$. It guarantees no exact maximum through the chosen endpoint and no unit copy gain. The open question is whether one can reduce the loss in (4) using the common obstruction in (2), or instead obtain recovery from repeated use of the same terminal points. The linear scales use the stated independence preprint. [Checks](restoration_table.py) test the finite matching, collision and assignment statements. This is a paper proof.
