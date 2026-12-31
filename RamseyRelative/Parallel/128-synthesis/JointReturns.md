# Joint returns and openings beyond the cap

The fixed-request count of [PairedExposure](PairedExposure.md) used the independence number of the admitted centres. A stronger exclusion controls how many centres can actually return **together with the surviving base**. With $s$ omissions and at most $L$ contacts per centre on the base, the resulting count is
$$
                              O(s^{5/2}+Ls^2).
$$
This gives simultaneous escapes for every opening through $C^{16/15}$ at its least Ramsey depth. In particular one can prescribe a safe seed of polynomial size and clear its closed neighbourhood first. We use the same original witnesses even for representatives that lose triangle supports in the opening.

## 1. Statement

Let $G$ be a four-clique-free graph of maximum order $n=L(C)>M(C)$ at a least failing cap. Safety in a graph excludes its bare edges and triangles. Delete any $Y$ of size $0\le k\le C^{16/15}$ and put $H=G-Y$. Write
$$
           l=\log C,\quad b=\min\{r:M(r)>k\},\quad m=M(b),
$$
where $M$ is triangle-free Ramsey order.

Take sets $B_i\subseteq V(H)$ safe **in $G$**, deficits $a_i=C-|B_i|$, and integers $t_i\ge4$. There is an absolute $c>0$ such that for sufficiently large $C$, if
$$
           \boxed{\quad\sum_i (a_i+t_i^2 C^{1-1/t_i})\le c C/l,\quad}        \tag{1}
$$
some inclusion-maximal intrinsically safe $T$ of $H$ satisfies
$$
                C-|T|<b,\qquad |T\cup B_i|>C+t_i\quad\text{for every }i.       \tag{2}
$$

For $t_i=4$ and $a_i\le C^{2/3}$ this permits $\Omega(C^{1/4}/l)$ comparisons throughout the larger opening range. The threshold for $T$ grows with the actual deletion, reaching $b=O(C^{8/15}\sqrt l)$. For smaller margins at $k\le C$ see [ShortRequests](ShortRequests.md).

## 2. Excluding large joint returns

The following lemma works in any four-clique-free graph of safe rank at most $C$. Fix a safe $B$ of deficit $a$. Call $P\subseteq B$ a request. A set $D$ outside $B$ returns on $P$ when $(B-P)\cup D$ is safe in the original graph.

**Simultaneous exclusion.** Remove at most $4Ca$ outsiders. On the remaining outsiders, for **every** request $P$ of size $s\ge1$ fewer than $4s$ vertices can return jointly.

As long as a request of size $s\ge1$ admits a joint return of size $4s$ among remaining outsiders, remove such a group and associate the request to the group. Let the total removed order be $R$. Keep each group independently with probability $1/(2C)$. Ignore all internal edges. The expected number of retained vertices minus retained **between-group** edges is at least
$$
                  R/(2C)-(RC/2)/(2C)^2=3R/(8C)
$$
by the degree bound from neighbourhood safety. Delete an endpoint of each retained between-group edge. The result can return on the union of the retained requests. Indeed any forbidden clique meeting two groups would require a between-group edge, and within one group the original certificate still works after further omissions. Expected order is therefore at most $a+R/(8C)$. This proves the bound. This extends the [independent group argument](PrivatePayments.md#2-one-exceptional-set-for-all-request-lengths) because the group certificates already account for their internal supported edges.

**Counting individual returns.** For a fixed request $P$ let $X$ consist of any remaining outsiders that can individually return and each have at most $L$ neighbours in $B-P$. Then
$$
                  |X|\le K(s^{5/2}+(1+L)s^2).                       \tag{3}
$$
To prove this, an independent subset of $X$ can return together, since each member returns individually. Hence $\alpha(G[X])<4s$. Every neighbourhood inside $X$ is triangle-free of order $O(s^2)$ by the elementary triangle-free Ramsey bound. Common neighbours in $X$ of the ends of **any original edge** are independent, so there are fewer than $4s$ of them.

The exact constraints on a joint return from $X$ are the following.

* Pairs that are bare in $G$, and pairs completing a triangle with a point of $B-P$.
* Original triangles inside $X$.

There are no singleton constraints by the choice of $X$. The pair degree at $x$ is at most $4s(1+L)$. Its original bare neighbours are independent. For each $w\in N_G(x)\cap(B-P)$ use the common-neighbour bound at $xw$. The number of internal triangles at $x$ is $O(s^3)$ by summing the same bound over the $O(s^2)$ neighbours of $x$ in $X$.

Sample $X$ with probability $p=c_0/(s(1+L)+s^{3/2})$ independently per vertex. With $v=|X|$, the expected sampled order minus surviving forbidden pairs and triples is at least
$$
                  vp-O(vs(1+L)p^2+vs^3p^3)\ge vp/2
$$
for small absolute $c_0$. Removing one point of each surviving constraint gives a joint return, hence $vp/2<4s$. This proves (3). The $L$ term counts only contacts capable of supplying an exterior triangle witness. No safe-rank comparison on an auxiliary graph with artificial bare edges is needed.

## 3. The pool and the template

Write $q$ for the number of comparisons. By (1), $q=O(C^{1/4}/l)$ and $t_i=O(l/\log l)$. Put $W=\bigcup_i B_i$. By [Ramsey growth](RankLoss.md#1-the-price-through-a-vertex),
$$
       n=\Omega(C^2/l),\qquad b=O(C^{8/15}\sqrt l),
       \qquad m\le k+b+1=O(C^{16/15}).
$$
The last inequality follows by removing a closed neighbourhood in a triangle-free Ramsey graph.

Start with the vertices outside $Y\cup W$, losing $o(n)$. For each $B_i$ remove the joint exceptions of Section 2 and all outsiders admitted after at most $t_i$ omissions. By [OmissionRecords, Section 1](OmissionRecords.md#1-a-deletion-price-for-outsiders) this costs in total
$$
                 O\left(C\sum_i(a_i+t_i^2 C^{1-1/t_i})\right).
$$
Take $c$ small. Also require at most $L=K C^{1/4}$ neighbours in $W$ per centre. This leaves a pool of order $N=\Omega(n)$ by total incidence at most $q C^2$ and a large absolute $K$. All of these tests are in $G$.

Take a triangle-free template $Q$ of order $m$ and independence $b$. Independently give each site a uniform pool centre $x$ and row $N_G(x)\cap W$. Put $p_*=C/N$. The chance of intersection for two rows is at most $Lp_*$ by conditioning on one row. Each site has at most $b$ neighbours in $Q$, so
$$
                       bLp_*=O(C^{-13/60}l^{3/2})=o(1).
$$

## 4. Summing the search records

Fix $B_i=B$, $t_i=t$. Use all original bare neighbour singletons and opposite pairs of original triangles as blockers at each centre on $B$. A failure is a nonempty independent group of $d$ sites whose blockers can be hit by fewer than $d+t$ points. Each centre needs at least $t+1$ points.

For clarity we specify the parts of the [paired search](PairedExposure.md#3-the-finite-search) used here. A minimal failure has $d\ge2$ and a minimum hitting set of size $d+t-1$. Each point is forced at two sites by blockers meeting this set only there. Starting with a root, process a connector and a newly touched site in each paired step. The pair costs at least $t+1$ payments. The private pairs on the remaining sites and the outside witnesses for their three-cycles permit holding back
$$
 H_d=\begin{cases}
       \lceil d/3\rceil & d<1000,\\
       \lceil(1/3+1/2000)d\rceil & d\ge1000
     \end{cases}
$$
sites until the entire payment set is known. This uses only the blocker lists and their hitting numbers. In particular it requires no upper bound on $k$.

Use the [same replay](PairedExposure.md#4-probability-of-a-record), with $s=d+t$. There are at most $K_1^s$ choices of phases, roles, payment counts and bits. Including pointer choices each nonheld site except the root costs at most $sp_*$. Each held site faces a specific already exposed request, hence by (3) costs at most
$$
                       K_2 s^2(L+1+\sqrt s)/N .
$$
For **one** held site use instead the crude bound $O(s^3/N)$ from independence below $4s$ and maximum induced degree $O(s^2)$. This also pays for the free root, since $s^3/N\le O(s)(sp_*)^2$ by $N\le C(C+1)$. The probability on a prescribed group is thus at most
$$
        K_3^s(sp_*)^d
        \left(\frac{K_3 s(L+1+\sqrt s)}{C}\right)^{H_d-1}.          \tag{4}
$$

Give a bad event on $d$ sites weight $2^d$ times its probability. There are at most $(d/m)(em/d)^d$ groups through a given site. Since $(s/d)^d\le e^t$ and $K_3^{O(t)}=C^{o(1)}$ uniformly, the total weight through a site for this size and index is at most
$$
              C^{o(1)}\,d p_* (K_4 m p_*)^{d-1} F^{H_d-1},
              \qquad F=K_5 C^{-1/5} l^{3/4}.                       \tag{5}
$$
Indeed $s\le b+t=O(C^{8/15}\sqrt l)$, so $s^{3/2}/C=O(C^{-1/5}l^{3/4})$ and $sL/C=O(C^{-13/60}\sqrt l)$.

For $2\le d<1000$, use $H_d-1\ge d/3-1$ and $mp_*=O(C^{1/15}l)$. The power of $C$ in (5) is at most
$$
                   -1+(d-1)/15-(d/3-1)/5+o(1)=-13/15+o(1).
$$
For $d\ge1000$, write $\beta=1/3+1/2000$ and bound $K_4 m p_*$ by $D=K_6 C^{1/15}l$. Bound (5) by
$$
           C^{o(1)}\,\frac{d p_*}{D F}\left(D F^\beta\right)^d .
$$
The base is $O(C^{-1/10000}l^{1+3\beta/4})=o(1)$. The prefactor apart from $d$ is $C^{-13/15+o(1)}$, so summation gives the same bound as for bounded sizes. Thus the weights summed over all $q$ indices at any one site are $o(1)$. Adjacent intersection events add at most $4bLp_*=o(1)$.

By [local avoidance](PrivatePayments.md#4-avoiding-the-failures-simultaneously) there is one simultaneous assignment with no bad event. Install $Q$ with its rows on $H$. Each row lies in a neighbourhood and adjacent rows are disjoint, so there is no four-clique. Every bare edge of $H$ persists because any edge inside a row already has its surviving centre as a tip in $H$. Template edges stay bare. A listed singleton from $G$ is isolated in its row, and every listed triangle on surviving points persists. Thus the original blocker tests used in the count are valid in the output even when $B$ itself is no longer safe in $H$.

An excess has old part $U$ and independent sites $J$ with $|J|>C-|U|$. Extend $U$ to a maximal safe $T$ in $H$. It has deficit below $b$. Failure of (2) would give $|B_i-U|\le C+t_i-|U|<|J|+t_i$ for some $i$. These omissions meet all listed blockers on $J$, contradicting avoidance. The output would gain $m-k>0$ vertices at cap $C$, proving (2).


## 5. Prescribing a seed and avoiding arbitrary points

Take any safe seed $S$ in $G$ and any forbidden region $Z$ disjoint from it. Suppose
$$
                  k=|N_G[S]\cup Z|\le C^{16/15}.
$$
For example $|S|\le C^{1/15}/3$ and $|Z|\le C^{16/15}/3$ suffice for large $C$. For any $q\le c_1 C^{1/4}/l$ safe sets $A_i$ in $G$ of deficit at most $C^{2/3}$ there is a single safe $U$ of $G$ containing $S$, avoiding $Z$, and satisfying
$$
      C-|U|< b-|S|,\qquad |U\cup A_i|>C+4\quad\text{for all }i .    \tag{6}
$$
Here $b$ uses the actual deletion $Y=N_G[S]\cup Z$. In fact $U=S\cup T$ with $T$ as in (2).

For every $i$ with $|A_i\cap Y|< b+4$, compare against $B_i=A_i-Y$ with $t_i=4$. These are safe in $G$ and have deficit at most $C^{2/3}+b+4$. Thus (1) holds for small $c_1$. Every skipped index satisfies $|T\cup A_i|\ge |T|+b+4>C+4$ automatically. The compared indices satisfy more precisely $|T\cup A_i|>C+4+|A_i\cap Y|$. Since $T$ is intrinsically safe in $H$, it is safe in $G$, and there are no edges to $S$. This proves (6). No maximality of $U$ in $G$ is asserted.

The unresolved issue is still the size and distribution of near-maximal selections. The argument pays for larger deletions while keeping the comparisons simultaneous. It does not remove the row intersection obstruction for arbitrary dispersed families or prove the comparison at every cap.

[Finite checks](joint_returns.py) exercise the exact pair and triple lists, sampling entire joint groups, and changes of support under deletion.
