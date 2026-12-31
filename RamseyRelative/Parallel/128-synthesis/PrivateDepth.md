# Full recovery or concentrated near-maxima on one row

A contact repeated across rows need not be paid for by counting all its occurrences. The small site selections are the only ones that can prevent full recovery. Even there, only traces missing the private blockers of one row matter.

This gives a different test from [OverlapPrices](OverlapPrices.md). The amount of overlap is unrestricted, even when a marked edge joins shared points. For any fixed number of rows with comparable prices we recover their **entire sum** if each private part alone blocks the first logarithmically many deficit levels. Failure forces exponentially many separated near-maximal traces on one row, each with a large simultaneous demand on the overlap. We also get a common payment version.

## 1. Statement

In a four-clique-free graph $H$ at safe cap $C$, take $r\ge2$ safe rows $A_i$. Safety excludes bare edges and triangles in $H$. A blocker on row $i$ is an isolated vertex of $H[A_i]$ as a singleton, or an edge of $H[A_i]$ as a pair. For a selection $U$ use the blockers contained in $U$. Call a point shared if it lies in at least two rows. Put $W_i$ equal to the shared part of $A_i$. A private blocker has no shared point. Isolates are always computed on the full row.

Fix $r$ and $D\ge1$. Take integer prices $p=\min_i p_i$, with
$$
 p_i\le Dp,\qquad
 p_i\le C-\max\{|U|:U\text{ safe and containing no blocker of row }i\}.
$$
Write $B$ for the maximum number of blockers on a row. Suppose $p$ grows and $\log(2+B)=o(p)$. There are constants $K,\epsilon>0$ depending only on $r,D$. Put $h=\lceil K\log(2+B)\rceil$.

For **any** set $Z$ of old vertices, at least one of the following holds for sufficiently large $p$.

* There is a four-clique-free output at cap $C$ of order $|H|+\sum_i p_i-|Z|$. It uses $p_i$ sites per colour with old contacts in $A_i$ and only bare edges between sites. It adds at most $\sum_i p_i g_i$ marks relative to $H$, where $g_i$ counts nonisolates in $H[A_i]$.
* For one row $i$ there are at least $\exp(\epsilon p)$ safe selections $U$ in $H$ avoiding $Z$, of deficit $d(U)=C-|U|<h$, containing **no private blocker** of $i$. Each satisfies
$$
                         |U\cap W_i|\ge p_i-d(U).                   \tag{1}
$$
Their traces on $A_i$ have pairwise symmetric differences at least $\epsilon p$. They can be extended to distinct inclusion-maximal safe $T$ still separated by $\epsilon p$ on that row, with
$$
                 d(T)+|T\cap Z|<h.
$$
The private blockers in $T$ are covered by fewer than $h$ points. For independent rows the separation already holds on $W_i$ for both families. For general rows the same $U$ are also separated by $\epsilon p$ on the two sets of shared points in Section 4, using the sum of the symmetric differences.

Here and below constants may be reduced to make the conclusions simultaneous. In particular it suffices for recovery that, for each $i$, avoiding its private blockers outside $Z$ costs at least $h$ ranks. No private price of order $p$ is needed.

At [maximum order](DistanceRecovery.md) with minimum marks, let $H$ be the intrinsic remainder after deleting any $k$ points of one first failure. If $\sum p_i>k$, the witness alternative holds for **every** $|Z|<\sum p_i-k$. Include equality when the mark bound is strictly below the marks lost. The row and selections can depend on the payment. Since a safe row has size at most $C$, the regime includes $p/\log C\to\infty$.

## 2. A sparse template with exact colour sizes

We need a triangle-free template $Q$ with independent classes of sizes exactly $p_i$ and maximum degree bounded in terms of $r,D$. For every independent set of $j\ge p/2$ sites choose a most used colour $i$. Then
$$
           l=p_i-j\ge0,\qquad
           \#\{\text{selected sites outside }i\}\le l .             \tag{2}
$$
In particular when $l=0$ the entire class and nothing else is selected. For fixed $i,l$ the number of possibilities is at most $(2rDp)^{3l+2}$, by omitting at most $2l$ points of class $i$ and selecting at most $l$ others.

**Construction.** Write $a=2r+2$ and choose a small fixed $\delta<1/(4a)$. For each ordered pair of distinct classes, independently repeat the following experiment $b$ times, for a sufficiently large constant $b$. Inject the source uniformly into $\lceil D\rceil$ slots per target point, joining each source to the owner of its slot. Take the simple union. Degree is at most $(r-1)b(1+\lceil D\rceil)$.

With probability tending to one, in each direction every source set of size $1\le s\le\delta p$ has at least $as$ neighbours. Indeed the probability of landing entirely in a given $as$-set in every round is at most $(as/p)^{bs}$. Sum against $\binom{\lfloor Dp\rfloor}{s}\binom{\lfloor Dp\rfloor}{as}$. For large fixed $b$ the summand is at most $(s/p)^{2s}$ by $\binom nk\le(en/k)^k$ and $a\delta<1$. The sum tends to zero by splitting at $\sqrt p$. Also every two sets in distinct classes each of size at least $\delta p/2$ have an edge. The probability of failure for one pair is at most $\exp(-b\delta^2p/(4D))$ by sampling without replacement, enough for the union bound on increasing $b$.

Any fixed list of $e\le6$ distinct edges is present with probability $O_{r,D,b}(p^{-e})$. Choose an orientation and round for each edge. Within one injection either the requirements conflict or each specified image costs $O(1/p)$ conditionally on the earlier images. Hence the expected triangle count is bounded. Two distinct triangles sharing a vertex have more edges than vertices in their union, so with probability tending to one none intersect. Choose an outcome with these properties and at most $\sqrt p$ triangles, and drop all triangle edges. Each vertex loses at most two neighbours. Sets of size at least $\delta p$ in two classes still have an edge by discarding the triangle vertices first.

For a selection as in (2), colour $i$ uses at least $p/(2r)$ sites. Every other class uses fewer than $\delta p$. If altogether $t>0$ sites occur outside $i$, some other class uses at least $t/(r-1)$ and excludes at least $2t$ points of class $i$ by expansion. Thus $j\le p_i-t$, also true when $t=0$. This proves (2).

## 3. One random installation

Attach each site of colour $i$ to all private points of $A_i$. For each shared point independently put a random ordering on the sites and take the local minima in $Q$ (earlier than every neighbour). Attach that point to the minima whose colours use it. Neighbouring sites have disjoint rows. This ensures bare template edges, no four-clique and no change of old marks. Deletion of $Z$ comes last and can only strengthen safety restrictions on surviving sets.

Say a site sees a blocker if it receives every point of that blocker. A selected site rules out every blocker it sees, by bareness for singletons and triangles for pairs. In particular **both ends must be seen at the same site**. If $\Delta$ bounds template degree, a specified blocker of that colour is seen with probability at least $\theta=(1+\Delta)^{-2}$. For a list of $s$ disjoint blockers and $u$ sites of that colour the probability that none sees any listed blocker is at most
$$
                   \exp(-\gamma su),\qquad
                   \gamma=\theta/(1+\Delta^2).                     \tag{3}
$$
Indeed greedily retain at least $u/(1+\Delta^2)$ sites at mutual distance at least three. Relative orders on disjoint closed neighbourhoods are independent, and different blockers use disjoint random inputs.

An excess of size $C+1$ uses $j>0$ independent sites and a safe old part $U$ avoiding $Z$ with $d(U)=j-1$. For every $i$ the blocker cover number on $U$ is at least $p_i-j+1$, since removing a cover leaves a compatible selection. Thus if $j\le p_i$ there is a disjoint list of $\lceil(p_i-j+1)/2\rceil$ blockers by maximal packing. For every used colour no private blocker is present, so the selected shared points cover all blockers there, proving (1) when $j<h$.

**Large selections.** With probability tending to one there is no excess with $j\ge h$. This estimate needs no count of the old safe sets.

For $h\le j<p/2$ take a most used colour, with at least $j/r$ sites. Its old list has at least $p/4$ members. Count just $\lceil p/4\rceil$ of them. By (3) a bound for the failure probability summed over these sizes is
$$
       \sum_{h\le j<p/2} r(rDp)^j B^{\lceil p/4\rceil}
                                      \exp(-\gamma pj/(4r)).
$$
This tends to zero for sufficiently large $K$. For $j\ge p/2$ use (2). The corresponding bound is
$$
 r\sum_{l=0}^{\lfloor Dp\rfloor}
       (2rDp)^{3l+2} B^{\lceil(l+1)/2\rceil}
                          \exp(-\gamma p(l+1)/(4r)).
$$
This too tends to zero since $\log(2+B)=o(p)$. In particular a single missed blocker when a whole class is used has been accounted for. Keeping this last range is what pays the full sum.

## 4. Extracting concentration on actual selections

For each row consider just the safe $U$ avoiding $Z$ of deficit below $h$ with no private blocker there. Project its present blockers onto shared points by deleting private ends. All projections are nonempty. They are determined by the two sets
$$
             X(U)=U\cap W_i,\qquad
             Y(U)=\{w:\{w\}\text{ is a projection}\}.
$$
In fact the pairs are all edges induced on $X(U)$. A private neighbour in $U$ can activate a singleton projection even when the shared point is not isolated.

Take a maximal family pairwise separated by more than $\eta p$ in **both** row distance and projected distance. The first measures symmetric difference on $A_i$, the second the sum of the symmetric differences on $X,Y$. Each representative contains at least $p/4$ disjoint blockers for large $p$. For any one site of this colour, independence over a fixed such list and the binomial lower tail imply probability at most $\exp(-\theta p/32)$ of seeing fewer than $\theta p/8$ members.

If every such family has size below $\exp(\eta p)$, with $0<\eta<\theta/64$, a union bound over representatives and sites gives a common installation seeing more than $\eta p$ members at every test. It also passes Section 3. Each possible $U$ is close to a representative in **at least one** distance. In row distance losing at most $\eta p$ points cannot destroy all the seen disjoint blockers. In projected distance the projections are still disjoint. A lost pair costs a change on $X$ and a lost singleton costs a change on $Y$. A surviving singleton can use a different private partner since that partner is always attached. Thus no small excess occurs either.

Otherwise use the separated family in the statement. Extend each member to an inclusion-maximal safe set in $H$. Fewer than $h=o(p)$ points are added, proving the claimed row separation and the cover assertion. For independent rows all selected row points were shared before extension. For marked rows we claim projected separation only before extension, since one extra private point could activate many singletons. This proves the theorem.

## 5. Paying for concentration once

Put $s=\sum p_i-k>0$ in the first-failure application. There is a constant $\xi>0$ depending only on $r,D$ such that even for marked rows
$$
  \min\{|Z|:\ |W_i-Z|\le p_i+\xi p\text{ for all }i\}\ \ge s .        \tag{6}
$$
Suppose such a payment of size below $s$ works. In the random installation each shared point on a given row attaches to any given site of that colour with probability at least $\lambda=1/(1+\Delta)$ independently across points. Put $\xi=\lambda/4$. With probability tending to one every site misses at most $p_i-\xi p$ points of $W_i-Z$. Indeed the expected number missed is at most $(1-\lambda)(p_i+\xi p)\le p_i-3\xi p$, and a binomial upper tail followed by a union bound suffices.

Take this event together with the large-selection test. In a small excess every blocker on any used row must meet the missed shared points of any one selected site there. Private points are all attached and $U$ avoids $Z$. This gives a cover of size at most $p_i-\xi p$, contradicting the required $p_i-h$ lower bound. This proves (6). With the strict mark saving, replace $s$ on the right by $s+1$. For example if the shared set is the same on every row, it needs more than $p+\xi p+s-1$ points. The stronger witness statement still applies if the sets are much larger.

## 6. The logarithmic scale can be necessary

Fix $r\ge5$ and a large integer $t$. Use the [position construction](LogSlack.md#5-a-logarithmic-window-can-be-necessary) without its centre. There are $n=t^2$ independent contacts $X$ and $n-t$ positions with one option for each contact at each position. Conflicts join two options using the same position or the same contact, and join each option to its contact. Replace every conflict by its own length-three path, say $P$ paths. This graph is triangle-free.

For an exact selected contact set $Y$ the largest independent size is
$$
                P+|Y|+\min(n-t,n-|Y|).
$$
Indeed each path pays one internal vertex except when both ends occur. Dropping an option involved in a conflict refunds at least one such point, leaving at optimum an injection into unused contacts. Thus the rank is $P+n$, attained on **every** $t$-subset of $X$.

Add $r$ disjoint sets $V_i$ of $u$ isolates, setting $C=P+n+ru$. Use rows $X\cup V_i$, of price exactly $p_i=t+u$ and private avoidance price $u$. In fact if a row omits $a$ common contacts but retains its private part, its price is $u+(t-a)_+$. Thus even one omitted common point loses the full price, and the shared order is quadratic in $t$.

* For $u=\lceil K'\log t\rceil$ with $K'$ sufficiently large the theorem adds all $r(t+u)$ sites. Each site has to respect only its own private part. In contrast, disjoint subrows of the given rows have total price at most $t+ru$, since at most one can use more than $n-t$ common points.
* For $ru\le(\log_2 t)/2$ no triangle-free template of $r(t+u)$ sites with adjacent rows disjoint can work, even giving every site free choice from **all** old contacts and private points.

For the latter assertion write $d=t+ru$, $b=ru+1$. Every independent site set has size at most $d$ by avoiding all contact and private points in the old selection. Every $b$ independent sites must together miss fewer than $t$ common contacts. Otherwise a rank-$P+n$ selection on missed contacts can accompany them. A site of degree at least $b$ must therefore have fewer than $t$ common contacts, by applying the test to its neighbours. There are at most $d$ such sites, since among $d+1$ one finds $b$ independent sites by a neighbourhood or greedy selection for large $t$, and these would see fewer than $bt<n-t$ common points.

There are at least $3d$ remaining sites for large $t$. Greedily choose $b$ independent ones, discarding neighbours at each step. At least $2d$ choices remain throughout since $b^2=o(d)$. Each common point is seen by at most $d$ sites by independence. Thus some choice misses at least half the as yet unseen points. The final set misses at least $n/2^b\ge t$, impossible.

This control is below Ramsey order and the lower bound concerns the indicated attachment method. It shows why full-price addition cannot simply ignore the small selections. We still have no general existence proof for the rows or an exclusion of the concentrated families at first-failure order. [Finite checks](private_depth.py) cover the template count, marked contacts and the position formula. The asymptotic theorem is a paper proof.
