# Recovering order by splitting old vertices in pairs

There is an order gain even when the bases cover every vertex, arbitrary support losses occur in the opening, and the rank has not dropped. The hypothesis is now a bound on **separated** maximal selections. The price is testing a deeper interval of deficits. The two copies of an old point are adjacent. A selection can use at most one, so a base that contains the old point pays automatically. This removes the independent patch requirement in [ContestedRows](ContestedRows.md).

## 1. Result

Safety in a four-clique-free graph forbids its triangles and its bare edges (edges without a common neighbour). A maximal selection means inclusion-maximal among safe sets. Fix $0<\epsilon<1$ and $\gamma>0$. Use a single four-clique-free graph $H$ of safe rank at most $C$, order $N\ge\gamma C^2/\log C$ and sufficiently large $C$. All input tests are intrinsic in $H$. Let $k$ and $h$ be integers with
$$
   0\le k\le C^{1-\epsilon},\qquad
   (\log C)^2\le h\le C^{\epsilon/16}.
$$
Write $M(b)=R(3,b+1)-1$ and take $b$ least with $M(b)\ge 2(k+1)+b$. Put
$$
   d_0=\lceil 8/\epsilon\rceil,\qquad t=128d_0^2 h,\qquad
   D=b+\lceil 3h+b/h\rceil t .
$$
Thus $D=O_\epsilon(h^2+\sqrt{(k+1)\log(k+2)})$ by [classical Ramsey growth](RankLoss.md#1-the-price-through-a-vertex). There is at least one of the following outcomes.

* A four-clique-free graph of order $N+k+1$ and safe rank at most $C$.
* At some integer deficit $0\le a\le D$, **more than**
$$
                        C^{2-\epsilon}\exp(a/h)                     \tag{1}
$$
maximal selections of size $C-a$ in $H$, with $|S-T|>h$ for every two different members. Their symmetric differences exceed $2h$.

In particular, take a maximum-order graph at the least failing cap and remove **any** $k$ vertices. Intrinsic safety implies safety on restoring vertices. The remainder meets the order hypothesis for an absolute $\gamma>0$, since the original order exceeds $M(C)$. The first outcome contradicts maximum order. Hence the second is compulsory after every such opening. This includes the original graph and singleton deletions, whether or not any vertex uniquely supported a lost edge. The same argument applies at maximum order at any cap. No weighted independence preprint or local rank enumeration is used.

## 2. What a small separated family buys

Suppose the second outcome fails. At each level through $D$ take a maximal family with the indicated separation. Call its members bases. Every maximal selection at that level differs from some base by at most $h$ points in each direction. We use these families for two different purposes. Only levels $a<b$ are used to install contacts. The deeper levels bound how many different vertices have cheap entries into each installation base.

For a base $B$ of deficit $a<b$, define $E_B$ to be all outsiders $x$ able to join $B$ after omitting at most $t$ points. Equivalently, a set of at most $t$ points hits all blockers of $x$ on $B$. The blockers are bare neighbours as singletons and pairs making triangles with $x$. We claim
$$
                  |E_B|=O_\epsilon((a+h^2)^3).                      \tag{2}
$$

**Proof.** Take an independent subset $I$ of $E_B$, of size $u$. Put $p=2h+\lceil a/h\rceil$. Each $p$-subset of $I$ can enter after at most $pt$ omissions. Use the union of its individual payments, since no forbidden clique uses two independent entrants. Extend the result to a maximal selection $S$. Its deficit is at most $a+pt\le D$. The approximating base $B'$ at that level contains at least $p-h$ of the entrants and has
$$
                       |B'-B|\le a+pt+h=:w,
$$
because $S$ retains all but at most $pt$ points of $B$. This argument transfers only the specified entrants, with no assumption that the approximating base contains the whole selection.

If $u\ge p$, draw the $p$ points uniformly without replacement. The probability that a fixed $B'$ contains at least $p-h$ of them is at most $2^p(w/u)^{p-h}$ by specifying positions. There are at most
$$
              Q=(D+1)C^{2-\epsilon}\exp((a+pt)/h)
$$
possible bases in this test. Hence $u\le w(2^p Q)^{1/(p-h)}=O_\epsilon(a+h^2)$. Indeed $p-h\ge p/2$, $\log C\le h$, $a/h\le p$ and $t/h$ is constant at fixed $\epsilon$. The bound also holds for $u<p$. The elementary Ramsey recursion $R(4,u+1)\le\binom{u+3}3$ applied at the maximum independent size proves (2).

## 3. Which old points can change status?

For a base $B$ as above let $F_B$ consist of points of $B$ absent from at least one maximal selection $S$ of the same size with $|B-S|\le h$. Then
$$
             |F_B|\le (2h+2h^2)|E_B|+h\binom{|E_B|}{2}.             \tag{3}
$$
In fact $S-B\subseteq E_B$. For a missing point $x$, maximality supplies a conflict at $x$ in $S+x$. At least one other point of the conflict is an entrant since $B$ is safe.

If there are two entrants $y,z$, they are adjacent and all their common neighbours in $B$ are absent from $S$. This accounts for at most $h$ possibilities per pair. If there is just one entrant $y$, consider its singleton and pair blockers on $B$. They are hit by $B-S$, and one of them meets that set just at $x$. Fix a maximal disjoint list of blockers. Its union $U$ has size at most $2h$ and hits every blocker. If $x\notin U$, the witnessing blocker must be a pair $xw$ with $w\in U\cap S$. At most $h$ pair partners of $w$ are possible since **all** partners must be omitted when $w$ is kept. This proves (3), with lists fixed per entrant rather than per selection.

Write $Z_B=E_B\cup F_B$. For a centre $x\notin Z_B$ there are two reliable possibilities for every maximal selection approximated by $B$.

* If $x\in B$, then $x\in S$.
* If $x\notin B$, then its blockers on $B$ have hitting number greater than $t$, so a disjoint list has more than $t/2$ members. Here and below use a maximal disjoint list, whose union is a hitting set.

The second possibility is useful only if different sites can keep their own contacts. We arrange this next.

## 4. Selecting owners with an allowance at each deficit

Put $r=k+1$ and $A=\lceil 16/\epsilon\rceil$. First exclude all $Z_B$ for $a<A$ among the installation bases. Each has size $O_\epsilon(h^{13})$ by (2) and (3). Their total cost is $O_\epsilon(C^{2-\epsilon}h^{13})=o(N)$. The remaining pool has size at least $N/2$.

Make $2r$ independent uniform draws from this pool. For each $A\le a<b$ we want at most $\lfloor a/2\rfloor$ draws in $Z_B$ for each base at that level. Here use the crude $|F_B|\le C$, without the quadratic term from (3). The expected number $\mu_B$ of these draws satisfies
$$
 \frac{\mu_B}{a}
 \le O_{\gamma,\epsilon}\left(
  \frac{C^{1-\epsilon}\log C}{C^2}
          (C+b^2+h^6)\right)
 \le C^{-\epsilon/2}
$$
for large $C$. We used $(a+h^2)^3/a=O(a^2+h^6)$ for $a\ge1$, the upper bound on $h$, and $b^2=O((k+1)\log(k+2))$. Specifying a violating subset of positions and using $\binom mj\le(em/j)^j$ gives failure probability at most $C^{-\epsilon a/5}$ for large $C$. Summed against (1) through all $a\ge A$ this tends to zero.

We can also require that no physical vertex is adjacent to more than $d_0$ draws. Each neighbourhood is safe, so $\Delta(H)\le C$ and $N\le C(C+1)$ by greedy colouring. The probability of even $d_0$ hits anywhere is bounded by $N(4rC/N)^{d_0}=o(1)$. Finally the expected number of positions equal or adjacent to another is $O(r^2(C+1)/N)=o(r)$. With positive probability the bounds hold and fewer than $r$ positions need discarding. Keep $r$ distinct independent owners $X$ from the survivors. All upper bounds persist.

## 5. Splitting every owner

Replace each owner by two sites. Put a triangle-free template on the $2r$ sites with independence at most $b$, including a matching joining the two sites of each owner. Such a template exists by taking a maximal matching in a triangle-free graph of order $M(b)$ and independence $b$. At most $b$ vertices remain unmatched. Restrict to the ends of $r$ matching edges.

For each old point outside $X$ independently allocate it uniformly to one of the sites whose owner sees it, if any. There are at most $2d_0$ choices. The row of a site consists of the points awarded to it. On a fixed base $B$, each owner outside $B\cup Z_B$ has its list of disjoint blockers, all outside $X$ by independence. Call a site unsuccessful on this test if it wins at most $h$ whole blockers on its owner's list.

For one tested site, wins on the disjoint blockers are independent with probabilities at least $(2d_0)^{-2}$. Their mean is at least $16h$, so the probability of failure is at most $\exp(-4h)$ by the elementary lower-tail estimate (or apply Markov to the exponential of minus the number won).

**Joint bound.** The probability that any specified $j$ tested sites fail on this base is at most $\exp(-4hj)$. To see this, compare each point's exclusive award with independent bits of the same marginals, one per possible site. Fix all other awards. Each site's failure indicator is a nonincreasing function of its own bit only. If one indicator already vanishes with bit zero, both products vanish. Otherwise the probability all fail under exclusivity is $1-\sum p_i$ over the bits that switch their indicators off, at most $\prod(1-p_i)$ under independent bits. Replace the points one by one and average over the other variables. At the end the sites are independent. This argument permits arbitrarily overlapping lists at different sites.

With positive probability, on each base of deficit $a<b$ at most $a-\lfloor a/2\rfloor$ tested sites fail. Indeed sum
$$
 \sum_{a=0}^{b-1} C^{2-\epsilon}e^{a/h}
           (2r\,e^{-4h})^{1+\lceil a/2\rceil}=o(1).
$$
Fix such an allocation. The same physical contact is never used twice, even across sites that are nonadjacent.

## 6. Decoding in the original remainder

Keep $H-X$ and join each site to its row. No four-clique appears. No two sites have a common old contact, and one site's row lies in an old neighbourhood, which is triangle-free. Every old edge now tipped by a site was supported by its owner in $H$. Thus no originally bare edge becomes marked. Template edges are bare. An old bare contact of the owner also gives a bare site contact since it is isolated in the owner's neighbourhood.

Suppose a safe output selection exceeds $C$. Let its old part be $T$ and its $j$ sites be $J$. Then $T$ is safe in $H$, and $C-|T|<j\le b$. Extend $T$ to a maximal $S$ in $H$ and take its approximating base $B$ of deficit $a<b$. Since each owner pair is adjacent by a bare edge, the selected sites have distinct owners.

At most $\lfloor a/2\rfloor$ selected owners lie in $Z_B$, and at most $\lceil a/2\rceil$ other selected sites fail their tests. Each remaining site forces a different point of $S-T$.

* An owner in $B$ is in $S$ and has been physically removed.
* An owner outside $B$ has more than $h$ disjoint blockers won by its site. One lies entirely in $S$ because $|B-S|\le h$. A singleton is a bare contact, and a pair makes a triangle with the site. Thus at least one point of that blocker is absent from $T$.

The second charges lie outside $X$ and in disjoint rows, so are separate from one another and all first charges. Consequently
$$
                C-|T|=a+|S-T|\ge a+(j-a)=j,
$$
a contradiction. The order is $N-r+2r=N+k+1$. This proves the alternative.

## 7. A full-union check independent of the entropy estimates

The finite split can work even when every point belongs to a maximum. Use a complete tripartite graph with three independent parts $A,B,D$, each of order $l\ge2$. All edges are marked, all maxima are unions of two parts and the rank is $2l$. Take $p\le\lfloor l/2\rfloor$ owners in $A$. Split each into an adjacent pair and give each of the $2p$ sites its own pair of contacts, one in $B$ and one in $D$, all contacts distinct. All old edges stay marked since $A$ has a surviving point.

An old selection missing $B$ or $D$ has size at most $2l-p$ and can take at most $p$ sites. Otherwise it misses the surviving part of $A$ and loses a distinct point in $B\cup D$ for every site taken. Thus the order grows by $p$ at rank $2l$. A failure arises if a site is given **no** contact, since then all of $B\cup D$ can accompany that site. These are actual input maxima, not independently specified tests. The control lies below Ramsey order.

The result gives no upper bound on the separated families. A family meeting (1) need not defeat every possible split. The open question is whether its actual exchanges can be used to fund a different opening. [Finite checks](paired_recovery.py) test the allocation comparison, the two kinds of charge and the intrinsic output constraints. These are paper proofs.
