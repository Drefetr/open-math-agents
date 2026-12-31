# Short requests at every scale

[PairedExposure](PairedExposure.md) required five omissions at every centre for every comparison. The main loss was excluding all centres that can join after only two, three or four omissions. We keep them. A local counting bound gives levels on the points of each representative. In a failing group, following a shared payment through short requests either restricts a draw to a small set or lowers the level. The same assignment works at the full opening and at zero deficit.

## 1. The result

Use a maximum-order four-clique-free graph $G$ of order $n=L(C)>M(C)$ at a least failure. After any $0\le k\le C$ deletions let $H$ be the intrinsic remainder, with its own bare edges and triangles forbidden. Put $l=\log C$, $b=\min\{s:M(s)>k\}$ and $m=M(b)$ for triangle-free Ramsey order $M$.

For any fixed $\epsilon>0$ and sufficiently large $C$, take $q\le C^{2-\epsilon}$ safe sets $B_i$ of $H$, deficits $a_i=C-|B_i|$, and $t_i\in\{0,1,2,3,4\}$. Put $g(0)=0$ and $g(t)=C^{1-1/t}$ for $t\ge1$. Write $W=\bigcup_i B_i$. For a sufficiently small absolute $c>0$, suppose
$$
 \boxed{\quad \sum_i(a_i+g(t_i))\le c C/l,\qquad
                         b|W|\le c C^2/l^2 .\quad}                 \tag{1}
$$
One inclusion-maximal safe $T$ of $H$ then satisfies
$$
                 C-|T|<b,\qquad |B_i\cup T|>C+t_i
                                 \quad\text{for all }i .            \tag{2}
$$

In particular for **two extra points** and $a_i\le b$, we can take
$$
             q=\left\lfloor c_1\sqrt C/l^{5/2}\right\rfloor
$$
even with disjoint regions and $k=C$. This follows from $b=O(\sqrt{Cl})$ and $|W|\le q C$. If $W$ already satisfies the regional bound, one extra point with bounded deficits allows $\Omega(C/l)$ comparisons. At **zero margin with exact maxima** the first inequality is automatic, allowing $C^{2-\epsilon}$ comparisons inside the same region. For example, if every maximal selection of deficit below $b$ lives there and has deficit zero, there must be more than $C^{2-\epsilon}$ distinct maxima. The regional bound itself can be replaced by the row intersection test in Section 6. The earlier theorem still applies separately to large positive margins.

## 2. A local supply bound after one exclusion

Take one common pool of $N=\Omega(n)$ centres outside $W$. As in [PairedExposure, Section 2](PairedExposure.md#2-centre-supply-and-the-price-of-a-fixed-request), exclude for each $B=B_i$ the exceptions from [PrivatePayments, Section 2](PrivatePayments.md#2-one-exceptional-set-for-all-request-lengths), and all centres admitted after at most $t=t_i$ omissions by [OmissionRecords, Section 1](OmissionRecords.md#1-a-deletion-price-for-outsiders). This costs at most
$$
          |W|+O\left(C\sum_i (a_i+g(t_i))\right)
$$
points. At $t_i=0$ the empty request admits at most $(C+1)a_i$ outsiders by greedy colouring, since any independent group of them joins simultaneously. We charge membership in the sets only once. Use $n=\Omega(C^2/l)$ and (1). A request $S\subseteq B$ admits $x$ if $x$ can safely join $B-S$, equivalently $S$ hits every blocker of $x$ on $B$. The blockers are bare neighbour singletons and the two opposite vertices of triangles.

For every nonempty $S$ the pool centres admitted by $S$ have independence less than $4|S|$, and as in that same reference their order is at most
$$
              O\left((1+|S|)^3\frac{\log\log(10+|S|)}
                                            {\log^2(2+|S|)}\right).       \tag{3}
$$
The empty request admits nobody.

**Local count.** For fixed $r\ge1$ and every $X\subseteq B$, the number of pairs $(x,S)$ with $x$ in the pool and $S\subseteq X$ an inclusion-minimal admitting request of size $r$ is at most
$$
                            K_r |X| C^{1-1/r}.                      \tag{4}
$$
Each such request lies in the centre's neighbourhood. At a fixed centre there are at most $2^r$ possibilities since branching on the first unhit blocker recovers every minimal request. It suffices to count centres, fixing one such request per centre.

Here is the adaptation of the sampling argument of OmissionRecords. If there are $V$ such centres, start them at weight one and process just $X$. Set $s=(128r)^2$, $p_0=2s C^{-1/r}<1$ for large $C$. At a point with current total user weight $U$, omit the point with probability
$$
              p=\max(p_0,\min(1,U/(C\sqrt s))).
$$
When $p=1$ keep weights unchanged. Otherwise split the users by successively removing whole neighbourhoods in their induced graph of weight greater than $U/s$, each an independent class since users all see the point. There are at most $s$ classes. On retention of the point zero all users. On omission choose the remainder with probability $1/2$ or each removed class with probability $1/(2s)$, selecting nobody in unused probability. Zero unchosen users and divide the chosen weights by their unconditional step selection probabilities given the history.

Means are preserved, individual weights never exceed $(2s/p_0)^r=C$, and positive weights certify that the entire request has been omitted. The conditional increase of ordered edge weight is at most $2U^2/(sp)\le2CU/\sqrt s$ when $p<1$, since only the remainder can contribute internal edges. Edges meeting one user preserve expectation. The sum of expected user weights over steps is $rV$. Thus expected final ordered edge weight is at most $(1+1/64)CV$ and expected omissions at most $|X|p_0+V/(128C)$.

Independently keep each centre with probability its final weight divided by $2C$. Expected sampled order minus unordered edges exceeds $V/(3C)$ for $V>0$. Deleting one endpoint per edge leaves an independent set admitted by the actual omissions, hence of size at most four times their number. This gives (4). The absence of an additive $Ca_i$ in (4) is essential for small $X$.

## 3. Levels for short requests

Fix $K=10^9$, $\delta=1/(8K)$ and $D_r=\lfloor K/r\rfloor$ for $1\le r\le K$. These large constants only simplify the asymptotic argument. Construct nested sets $X_0=B$ and $X_{j+1}\subseteq X_j$ by retaining a point if for some $r\le K$ it belongs to more than $C^{1-\delta}$ pairs from (4) of size $r$ in
$$
                          X_{\max(0,j+1-D_r)} .
$$
Then $|X_j|\le C^{1-j/(4K)}$ up to $j=4K+1$, so the last set is empty. Indeed by (4) and induction the contribution at step $j+1$ for size $r$ is at most
$$
 rK_r C^{1-(j+1)/(4K)} C^{-1/r+\delta+D_r/(4K)} .
$$
The last exponent is at most $-1/(2r)$, absorbing all fixed constants and the finite sum.

Write $L(w)=j$ for a point removed at step $j+1$. For a short minimal request $S$ of size $r\le K$ call $w\in S$ light for $S$ if
$$
                      \min_{u\in S} L(u)\ge L(w)+1-D_r .
$$
For fixed $w$ there are at most $K C^{1-\delta}$ possible centres having any such request with $w$ light. Every minimum-level point of a short request is light. Conversely, entering a request at a point that is not light drops the level by at least $D_r$ upon moving to a minimum. Shorter requests force larger drops.

## 4. Many short requests in one minimal failure

Draw independent uniform pool centres at sites of a triangle-free template $Q$ of order $m$ and independence $b$. The row is the centre's entire neighbourhood in $W$. Fix $B,t$ and an independent group of $d$ sites minimally failing the requirement that every nonempty subgroup of size $u$ needs at least $u+t$ omissions on $B$ to hit all its blockers. As in [PairedExposure, Section 3](PairedExposure.md#3-the-finite-search), $d\ge2$, a minimum payment set $P$ has size $d+t-1$, and each point of $P$ has two distinct private sites, each listing a blocker meeting $P$ only at that point.

At each site choose a smallest admitting request $S_v\subseteq P$. Call it tiny for $|S_v|\le4$, short for $|S_v|\le K$ (including tiny), and long otherwise. A private site for $w$ necessarily has $w\in S_v$. Put $\xi=10^{-5}$. Suppose at least $\xi d$ requests are tiny.

A finished site has all its blockers hit by payments in $P$. To finish a short site expose its entire $S_v$ by branching from scratch on the first unhit blocker, and add all new points to the payments. This uses at most $K$ bits per site even with repetitions. For a long site branch only on blockers still unhit by payments, paying one new point of $P$ each time. This uses at most $d+t-1$ bits in total. A site is touched when a payment occurs in its blockers. A short site is ready if some paid point is light for $S_v$.

Finish one root. Until done, at least one unfinished site is touched. Otherwise the paid and unpaid parts separately cover a nontrivial partition, contradicting minimality. Use the following rules with fixed index order.

1. Finish the first ready site or touched long site, taking the first in their union. Repeat this priority whenever outside a chain.
2. If none exists start a chain at the first touched site. It is short and not ready. Finish it. A minimum-level point $w$ of its request is newly paid. Some other private site for $w$ is still unfinished, since any previously finished private site would already have forced this payment.
3. Follow to such a site. If it is long, finish it and end the chain. If it is ready, end the chain **without** finishing it, returning to rule 1. Otherwise finish this next short site and continue from a newly paid minimum as in rule 2.

Every continuing short site lowers the incoming level by at least $D_r$, since $w$ belongs to its request and it is not ready. Thus each chain contains at most $1+4K/\lfloor K/4\rfloor\le 20$ tiny sites. A long endpoint was untouched at the start of its chain, by priority. The chain therefore adds more than $K$ payments in total, since only its new points can hit the endpoint's blockers. There are at most $(d+t-1)/K$ such endings. Every other ending is followed before the next chain by a distinct ready draw, because the ready site remains unfinished and readiness persists. If $A$ sites are processed as ready draws,
$$
              \xi d\le 1+A+20(A+(d+t-1)/K).
$$
For all sufficiently large $d$, $A\ge \xi d/50$.

**Counting without look-ahead.** Record roles, payment counts and bits at cost at most a constant to the power $d$. Every nonroot has one pointer to an earlier payment, identified by site and local new-payment number. A ready draw points to a light paid point. A chain follower points to the new payment at its immediate predecessor. All other draws point to a payment in their blockers. Record whether a step continues immediately to a follower. A deferred ready site is not a follower. It receives only its ready pointer.

Followers are thus identified by the address of the predecessor. Outside immediate continuations replay the first rule-1 site with available pointer, otherwise the first chain start with available pointer. Any later rule-1 site with available pointer is already eligible, and any later chain start with available pointer is touched. The actual next draw always has its pointer available. These facts prove replay by induction. No order of sites or second pointer needs recording. The short-request bits reconstruct the whole local request before merging it with payments. For long endpoints only the new points are needed.

Write $p=C/N$. There are at most $d+t$ choices per pointer. Each costs probability at most $p$ since the centre sees the specified point. A ready pointer costs at most $Kp C^{-\delta}$ by Section 3, testing the existence of any qualifying request. All tests apply to fresh independent draws after the addressed point is known. Leaving the root free and including all records gives the bound
$$
                    (K_1 dp)^{d-1} C^{-\delta\xi d/50}              \tag{5}
$$
for fixed sites and sufficiently large $d$. Here and below absolute constants may depend on the fixed $K$. The tiny fraction is measured in the same failure, not over the centre pool.

## 5. Few tiny requests

Suppose fewer than $\xi d$ sites are tiny. Use the paired search of [PairedExposure, Sections 3–4](PairedExposure.md#3-the-finite-search) on the same $P$. Finish a root, then while untouched sites remain, finish a connector that must reach one and then that partner. The connector existence and replay proofs use only $t\ge0$. In particular, if $X$ consists of points of $P$ appearing in blockers at untouched sites, some touched unfinished site has a blocker meeting $P$ entirely within $X$. Otherwise $X$ and $P-X$ cover the two sides separately. The availability of this blocker at a later turn implies its availability at earlier turns while its site was unfinished, since $X$ only shrinks.

Each partner was untouched before the pair. Thus at least $|S_v|$ new payments are needed for the pair with partner $v$, by the minimum **within $P$**. The same holds for the root. For $h$ sites processed at this stage the number $e$ of unpaid points therefore satisfies
$$
             e\le d-2-5(h-1)/2+5\xi d .
$$
Indeed at most $\xi d$ bills can fall short of five and $t\le4$. On the remaining $d-h$ sites draw one edge per unpaid point between two private sites. Remove $z$ vertices of degree at least three as in the paired proof. Its path and cycle bound gives at least
$$
                     d/3+(h-1)/6+z/3-5\xi d/3
$$
sites that can be held back until all payments are known. This exceeds $\beta d$, $\beta=1/3+1/2000$, if $h-1\ge .004d$ or $z\ge .002d$.

Otherwise for $d\ge1000$ use the same [triangle witness argument](PairedExposure.md#getting-strictly-beyond-one-third). If at least $.06d$ remaining vertices are outside triangle components, the path and cycle estimate there suffices. If not, more than $.93d$ vertices are on triangles. Each triangle's three points must be needed by a blocker at an outside site, since otherwise dropping the points covers the other $d-3$ sites with $d+t-4$ payments. Finishing two sites on early triangles can thus save a second site on late triangles, giving at least $.93d(7/6)/3>\beta d$ held sites. The proof and the constant number of phases are unchanged.

For arbitrary bounded $d$, even without any tiny-count restriction, we can always hold back one site. Finish a root and repeatedly finish the first touched site until only one is left. It must be admitted after the specific payments exposed, since each point in $P$ is private at two sites. One pointer per nonroot except the last replays the order.

## 6. Simultaneous assignment

Use bad events for adjacent row intersections and for minimal failures at each index on each independent group. Give an event on $d$ sites weight $2^d$ times its probability. We bound the total through a single site.

* For adjacent rows the weight is at most $4b\rho$, where $\rho$ is the probability that two independent pool draws have a common neighbour in $W$. By neighbourhood safety $\rho\le |W|p^2$, so this is at most $1/8$ for small $c$. One can replace the regional inequality in (1) by $4b\rho\le1/8$ on any pool of order $\Omega(n)$ outside $W$ satisfying the two exclusions in Section 2.
* For $d$ below any fixed threshold, the one-held-site search costs $O_d(p^{d-2}/N)=O_d(p^d)$ using (3) and $N\le C(C+1)$ by greedy colouring. For $t\ge1$ we also charge the root. It must be admitted by some request of size at most $d+t-1$, which by (4) with $X=B$ has probability $O_d(l C^{-1/(d+t-1)})$ after summing over the bounded request sizes. This factor multiplies the preceding bound because the remaining tests are conditional on the root. There are at most $m^{d-1}$ groups through a site, so the total per positive-margin index over bounded sizes is $o(C^{-1})$, using $m\le2C$ and $p=O(l/C)$. For $t=0$ simply enumerate the at most $C^{d-1}$ choices for $P$ in the probability bound. Each admits only $O_d(1)$ centres by (3). Thus the weight through a site is $O_d(m^{d-1}C^{d-1}/N^d)=C^{-2+o(1)}$ per such index.
* Above a sufficiently large absolute threshold, the many-tiny estimate (5) summed over at most $(em/d)^d$ groups and weighted is at most
$$
                  O(C)(K_2 l)^d C^{-\delta\xi d/50}
$$
since $1/p=O(C)$. This tail is $o(C^{-2})$ per index by choosing the fixed threshold large enough.
* For few tiny sites above the threshold, the [paired record estimate](PairedExposure.md#4-probability-of-a-record) applies by Section 5, with $s=d+t$. One held site pays for the free root. Each further held site has the fixed-request price (3). The bound before counting groups is
$$
   (K_3 dp)^d\min\left(1,\frac{K_3 s^2\log\log(10+s)}
                                  {C\log^2(2+s)}\right)^{\beta d-1}.
$$
For $d<C^{1/8}$, after counting and weighting this is at most $(K_4 l)^d C^{-2(\beta d-1)/3}$, again summable to $o(C^{-2})$ above the threshold. For $d\ge C^{1/8}$ use [the two ranges of the paired estimate](PairedExposure.md#5-one-assignment). At $k<\sqrt C$ the template order is $O(\sqrt C)$ and the crude group count suffices. Otherwise with $y=d l/b$ and $\beta'=1/3+1/4000$ the weighted bound summed over groups of this size is
$$
       \left[K_5 l e^{-\gamma y}
           \left(K_5 y^2\log l/l^3\right)^{\beta'}\right]^d
$$
by the independent group count and $b^2=O(Cl)$. This base tends uniformly to zero because $3\beta'>1$.

Summing over $q\le C^{2-\epsilon}$ with at most $cC/l$ positive-margin indices leaves total weight below $1/4$ through each site. The [local avoidance and installation argument](PrivatePayments.md#4-avoiding-the-failures-simultaneously) gives one four-clique-free graph on $H$ and $Q$. Rows lie in neighbourhoods, adjacent rows are disjoint, and all blockers give actual forbidden contacts or triangles. Old and template bare edges persist. A safe excess would give old part $U$ and independent sites $J$ with $|J|>C-|U|$. Extend $U$ to a maximal $T$ in $H$. It has deficit below $b$. Failure of (2) gives an $i$ with $|B_i-U|\le C-|U|+t_i<|J|+t_i$, hitting all blockers on $J$. This contradicts avoidance. The order gain $m-k>0$ proves (2).

The remaining issue is a cover meeting both parts of (1), or a different recovery for families escaping it. In particular large dispersed unions can still make adjacent rows interfere. [Finite checks](request_levels.py) exercise level windows, the transition to a long endpoint and one-pointer replay. The asymptotic estimates are paper proofs.
