# Shared costs of overlapping returns

[UniformExchanges](UniformExchanges.md) prices all compatible moves on one residual base. We use that price to merge overlapping groups and to count the **actual exterior conflicts** that prevent the merge from admitting outsiders. The new price holds even when the union of the proposed moves exceeds the short-exchange budget.

In particular, a large repeated obstruction at one owner cannot pay for the outsiders it blocks. Unless many base points lack small tight returns, Ramsey order forces many distinct base–owner pairs with large independent sets of common neighbours. Those neighbours must also face a second family of conflicts after the repeated owner is removed.

## 1. The residual sets and the overlap rule

Take the sets $A,T',X'$ of [UniformExchanges, Section 1](UniformExchanges.md#1-the-simultaneous-inequality). Write $J_u=G[N(u)\cap A]$. For $U\subseteq T'\cup X'$ let $\tau(U)$ be the minimum vertex cover size of the union of the $J_u$ for $u\in U$. The exterior pool $T'$ is originally safe. For $Y\subseteq T'$ and $Z\subseteq X'$ with $Y\cup Z$ originally safe,
$$
             \tau(Y\cup Z)\ge (1-\lambda)|Y|+(1-\mu)|Z| .       \tag{1}
$$
Use $\lambda=1/(2h+2)$ and $\mu=1/2$ unless specified. In particular $\tau(Y)\ge |Y|$ for $|Y|\le h$. Each $x\in X'$ has at most $L$ neighbours on $A$. Adjacent exterior points have disjoint neighbourhoods on $A$. All bare edges and triangles are original.

Fix **any** covers $H_y$ of $J_y$ for $y\in T'$, using only nonisolated vertices. Write $H(Y)=\bigcup_{y\in Y}H_y$. Call $Y$ tight when $|H(Y)|=|Y|$. For tight $U,V$ with $|U\cup V|\le h$, both their union and intersection are tight, and
$$
                     H(U\cap V)=H(U)\cap H(V).
$$
Indeed the two image sizes on the left of the submodular inequality
$$
 |U\cup V|+|U\cap V|\le |H(U\cup V)|+|H(U\cap V)|
                   \le |H(U)|+|H(V)|
$$
must attain equality. Moreover **any** union of tight groups of individual size at most $h$ has image size at most its order, even if the union is large. On adjoining one group, its intersection with the previous union has size at most $h$, so its image is at least that large and is shared. Induct on the number of groups.

Fix $2r\le h$. For each $v\in A$ in the image of a tight group of size at most $r$, there is a unique smallest such group $Y_v$, by repeated intersection. Call the other points $U_0$. Minimality implies that the bipartite incidence graph on $Y_v,H(Y_v)$ is connected: otherwise each component is tight by the short bound, and one smaller component already covers $v$. In particular each $y\in Y_v$ is reached from $v$ by a path of at most $2r-1$ actual base–owner edges.

## 2. A simultaneous price on the actual terminal conflicts

For each outsider $x$ for which $J_x[U_0]$ has no edge, take **any** cover $D_x\subseteq A-U_0$ of $J_x$ using only its nonisolated points. Put
$$
               W_x=\bigcup_{v\in D_x}Y_v,\qquad |W_x|\le rL .
$$
More generally $W_x$ may be any union of small tight groups whose image covers $J_x$, with this same size bound. For any independent set $Z$ of these outsiders put $W=\bigcup_{x\in Z}W_x$. Its image covers the links of $W\cup Z$ and costs at most $|W|$ by Section 1.

On $W$ record, separately for each $x\in Z$, the singletons $\{y\}$ with $xy$ bare and pairs $\{y,z\}$ with $xyz$ a triangle. Write $\beta$ for the smallest subset of $W$ meeting all these records. Dropping such a set leaves $W$ compatible with $Z$, since both sides are safe and $Z$ is independent. Apply (1) with the surviving owners, retaining the entire old image as a cover. This proves
$$
    \boxed{\displaystyle
          \beta\ge\frac{(1-\mu)|Z|-\lambda |W|}{1-\lambda}
                 \ge \frac{1-\mu-\lambda rL}{1-\lambda}|Z|.}      \tag{2}
$$
For $h\ge2rL$ this is at least $|Z|/4$. There is **no bound on $|Z|$**. The argument pays for a shared owner just once and allows triangles using owners contributed by different outsiders. The cover system must be common. The starting covers $D_x$ can differ.

In particular after vetoing any $q$ owners there are at least $(|Z|/4-q)/2$ records avoiding the veto with disjoint owner sets, by taking a maximal disjoint family. One can also insist on distinct outsiders, with a different constant, as follows.

### Keeping the outsiders distinct

Suppose every $x\in Z$ is anticomplete to $W_{x'}-W_x$ for every other $x'\in Z$. All its records are then on $W_x$. This condition holds automatically for a singleton but is **not** assumed in (2). Without it, to pack disjoint records take a maximal family of actual conflicts on $Z\cup W$ avoiding the $q$ vetoed owners, disjoint on both sides. For $m$ choices remove their $m$ outsiders. Apply (2) anew to the remaining outsiders and the union of just their groups, which is contained in $W$. The veto and at most $2m$ used owners cover all remaining records by maximality. Hence
$$
                         9m\ge |Z|-4q.                            \tag{3}
$$
The outsider in each packed conflict belongs to $Z$. Its owners belong to the common union, not necessarily to its own proposal.

## 3. Many repeated contacts or many uncovered points

Put $N=|X'|$, assume $h\ge 2rL$, and keep the cover system fixed. If $|U_0|<N/C$ then more than $N/2$ candidates have no edge on $U_0$, since each point has degree at most $C$. For each such candidate take the cover of **all** nonisolated points outside $U_0$. By (2) for the singleton there is a bare or triangle record on $W_x$.

In fact call a point $v\in D_x$ clean if $Y_v$ avoids all owners participating in these records. The clean points cannot cover $J_x$, since their union of groups would have no records, contradicting (2) applied just to that proposal. Thus some edge of $J_x$ has neither endpoint clean. At least one endpoint $v$ is outside $U_0$. Choose a participating owner $y\in Y_v$. If $x$ misses $U_0$ altogether, both endpoints admit this choice.

This assigns $x$ to $(v,y)$. It sees both, so $vy$ is absent by the cleared cut. Thus the incidence path in Section 1 has length at least three. All candidates assigned to this pair are independent, since they share $v$. Each assignment is witnessed by an actual exterior conflict, and $v$ lies on an actual edge of $J_x$.

There are at most $Cr$ possible pairs. Those with fewer than $N/(4Cr)$ assignments account for at most $N/4$ candidates. Greedily select a remaining pair and discard all pairs using its base point or its owner. Each step consumes at most $2C$ assignments by the degree bound. Consequently we have
$$
 \boxed{\quad |U_0|\ge N/C\quad\text{or at least }N/(8C)
 \text{ disjoint pairs each with at least } N/(4Cr)
 \text{ assigned outsiders.}\quad}                               \tag{4}
$$
The pairs are disjoint at their endpoints. The paths need not be disjoint. The outsider lists are disjoint across pairs and independent within each pair. On each list of size $b$, (3) with $q=1$ gives at least $(b-4)/9$ disjoint additional conflicts avoiding the assigned owner. This is the part not supplied by the multiplicity count alone.

## 4. Consequences and limits

At first-failure order use the parameters in [UniformExchanges, Section 2](UniformExchanges.md#2-all-short-exchanges-at-once). With $L$ a sufficiently large constant times $\log C$, $h\ge2rL$ and $(h+1)s\log C=o(C)$, we have $N=\Omega(C^2/\log C)$. Thus for **every** fixed cover system, either $\Omega(C/\log C)$ points lack small tight groups or $\Omega(C/\log C)$ disjoint pairs each carry $\Omega(C/(r\log C))$ independent outsiders. For $r=o(C/\log C)$ their additional disjoint conflicts grow as well. Nothing requires that the same pairs work across different cover systems.

In the first alternative there is a local surplus. For each $v\in U_0$ every group $Y$ of size at most $r$ whose image contains $v$ has $|H(Y)|\ge |Y|+1$. Thus the owners in each such group can be matched into the image even avoiding $v$, by Hall on every subfamily. For $r=1$ and singleton covers throughout, local Hall gives distinct centres, and the second alternative is impossible because the paths would have length one.

### Control with repeated and private conflicts

Take $q+1$ disjoint copies of the [local control](AdaptiveExchanges.md#4-a-local-obstruction-at-exact-cap) without its outsider. Number them from zero to $q$. Add independent outsiders $x_i$ for $1\le i\le q$, each seeing $a,b$ and $t_j,t_k$ in copy zero and in copy $i$ only. The four-clique exclusion and cleared cut conditions hold since each outsider has the same local row in two anticomplete copies. The base is maximum of size $8(q+1)$: each private copy with its outsider contributes at most eight by the original control, and copy zero contributes at most eight. These bounds use the same internal bare edges and triangles as in the full graph.

In each copy use covers $\{a,j\},\{b,k\},\{j\},\{k\}$ for the four corresponding owners. For $r=2$ the smallest tight group covering $a$ is $\{t_a,t_j\}$, and similarly for $b$. All outsiders can be assigned to the same pair $(a,t_j)$ in copy zero. If all four owners of copy zero are vetoed, each outsider still has a distinct private bare conflict in the union of the proposals using all incident base points. The order is below twice the cap. This demonstrates coexistence of both layers of conflicts locally, without testing the Ramsey-order obstruction.

The common covers in Section 1 cannot be discarded without further accounting. For example, two plans using the same owner with a single link edge can cover it at opposite endpoints. Each plan spends one point but the union spends two for one owner. Also the second conflicts in (3) can involve different groups from the first ones. The remaining problem is to choose the covers to exclude the local surplus or to turn the multiple conflicts into recovery. No unconditional growing-width conclusion follows here. [Checks](shared_returns.py) exercise overlap, joint prices, distinct records and the control. The argument is on paper.
