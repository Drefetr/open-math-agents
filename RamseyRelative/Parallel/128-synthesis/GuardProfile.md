# Adding the guard packing profile without truncation

The relevant quantity for [GuardPacking](GuardPacking.md) can be a **sum over depths**, even when every one-depth test falls short. The same contacts may occur in the packings at all depths. A selection of $j$ new sites can only use components reserved at depths below $j$. This removes the need to pay for higher reservations when testing that selection.

For a fixed linear recovery target, the resulting bound in a maximum-order graph is
$$
          \boxed{\displaystyle \sum_{t=H_0}^{p} P(t)=O_a(p),
             \qquad H_0=\lceil K_a\log(2+B/p)\rceil .}              \tag{1}
$$
Here $P$ counts disjoint subrows of **one** deep row using its original blockers. Section 4 also prices guards elsewhere by their interference with that row. The bound has no truncation by $t/\log(2t)$ as in [LayeredRecovery](LayeredRecovery.md). It applies to this more specific profile in the presence of the deep row. We prove a stronger version with one distribution on actual witness lists for all the scales, and give a separation from both earlier tests.

## 1. Setting

Let $H$ be four-clique-free at safe cap $C$. A safe set avoids bare edges and triangles. Fix a safe row $A$ and list the $B$ blockers consisting of singletons at isolates of $H[A]$ and pairs at edges of $H[A]$. For $J\subseteq A$ put
$$
 f(J)= C-\max\{|U|: U\text{ safe in }H,\quad
             U\text{ contains no listed blocker contained in }J\}.
$$
Keep the list fixed. In particular a new isolate on trimming $A$ gives no extra credit. Suppose $f(A)\ge p$ for a sufficiently large integer $p$. Call $J$ a guard at depth $t$ if $f(J)\ge t$. Let $P(t)$ be their disjoint packing number, allowing repetitions of the empty guard.

Fix $a\ge2$, set $m=\lceil ap\rceil$ and suppose $H$ results from deleting $k<m$ vertices of a [maximum-order first failure](DistanceRecovery.md) at cap $C$. The theorem holds also whenever adding $m$ sites at cap $C$ is impossible. We take $H_0\le p/2$ in the statement. If the lower logarithmic scale is already above $p/2$, the argument below is not asserted. In the applications $B\le C+C^2$ and $p/\log C\to\infty$ suffices.

Fix one triangle-free graph $F$ of order $q$, independence number $s$ and maximum degree $\Delta$ with $q>4as$, using [Ramsey growth](RankLoss.md). A layout at level $t$ assigns a guard at depth $t$ to each vertex of $F$, with disjoint guards across edges. Write $W$ for their union. Let $D(t)$ be the fractional packing number of these unions with capacity one per point of $A$. Explicitly, assign nonnegative weights to layouts with total weight through any point at most one, maximizing total weight. Use zero when no layout exists. Then
$$
                 P(t)\le qD(t)+q-1,                               \tag{2}
$$
by grouping disjoint guards in batches of $q$.

## 2. One witness distribution at all depths

Allow **any** fixed payment $Z\subseteq V(H)$ with $|Z|<m-k$ in the first-failure case. Otherwise take $Z=\varnothing$. Use records $(U,j,X)$ with

* $H_0<j\le p/2$ integral and $U$ safe in $H$ of size $C+1-j$, avoiding $Z$,
* $X$ one point apiece from $\lfloor p/32\rfloor$ disjoint blockers contained in $U$.

If there is any layout at any integer depth in $[H_0,p/2]$, there is **one probability law** on records such that for every layout in that range
$$
       \mathbb E\left[{\bf1}_{j>t}\frac{|X\cap W|}{j|X|}\right]
                              >\frac{\eta}{p},                    \tag{3}
$$
where $\eta>0$ depends only on $a,F$. In particular the supporting records must lie strictly beyond the tested depth. When there is no layout the profile estimate follows at once from (2).

**Proof.** Take any probability law on layouts, mixing their depths freely. For a contact $v$ put
$$
               \pi_j(v)=\Pr(t<j,\ v\in W).
$$
We claim there is a record all of whose points have $\pi_j(v)>\eta j/p$. Suppose otherwise.

Use $\lceil m/q\rceil$ disjoint copies of $F$, trimming the last one to reach order $m$. Call the resulting template $Q$. It has independence number at most $p/2$ for large $p$. Draw a layout independently on each entire copy and require each remaining site to see its assigned guard. Write $D_v$ for the sites required to see $v$. This is independent. Let $D_v^{<j}$ count only the sites in copies assigned depth below $j$, using set notation for this restriction.

As in [the reservation estimate](GuardPacking.md#2-reserving-contacts-without-exhausting-them), fix the draws so fewer than $p/16$ points fail any test
$$
              \pi_j(v)\le\eta j/p\quad\Longrightarrow\quad
                      |D_v^{<j}|\le j/(8\Delta).
$$
Indeed for each eligible $v,j$ the number of contributing copies has mean at most $(a+1)\eta j$. Each contributes at most $q$ sites. Taking $\eta\le 1/(32q\Delta(a+1))$, the exponential moment at one gives failure probability at most $\exp(-j/(16q\Delta))$. Sum for $j>H_0$ and over at most $2B$ points and increase $K_a$.

Now give each contact an independent uniform order of the sites. Attach it at $D_v$ and at all local minima of its order outside $D_v\cup N_Q(D_v)$, testing against all neighbours. Adjacent sites have disjoint rows. Site edges stay bare, old bare edges receive no tip and there is no four-clique. Delete $Z$ last. An excess after deletion was safe before it, with old part $U$ avoiding $Z$ and independent site part $I$ of size $j$. Trim to total size $C+1$. Each selected site excludes every blocker it sees in full, hence forces $j>t$ for its own copy. In particular $j>H_0$.

A blocker cover in $U$ has size at least $p-j+1$ by the full price on $A$. Take a maximal disjoint list, of size at least $p/4$. Drop all members touching exceptional points. Fewer than $\lfloor p/32\rfloor$ remaining members touch points with $\pi_j(v)>\eta j/p$, or they yield the claimed record. Keep $b=\lfloor p/8\rfloor$ members avoiding both problems.

For each retained blocker at most $j/4$ sites of $I$ can be disabled by neighbouring reservations on its one or two points. Indeed **a neighbour belongs to the same copy**, so only $D_v^{<j}$ matters. Choose at least $j/(2(1+\Delta^2))$ available sites at mutual distance at least three. Each sees the blocker with probability at least $(1+\Delta)^{-2}$, independently by disjoint closed neighbourhoods. Different blockers use independent orders. The probability that any candidate site set and eligible list escape is at most
$$
           2^m\binom{B}{b}\exp\left(-\frac{H_0 b}
                          {2(1+\Delta^2)(1+\Delta)^2}\right)<1
$$
for large enough $K_a$, by the ordinary binomial estimate. This would give the impossible recovery. Thus the record exists for every law on layouts.

The finite game with the displayed payoff in (3) now has value strictly above $\eta/p$ by compactness and minimax. Indeed for any law on layouts the record just found has expected payoff $\sum_{v\in X}\pi_j(v)/(j|X|)>\eta/p$. This proves (3), including the common exclusions. The law may depend on $Z$.

## 3. Summing the payments

For every level put
$$
        y_t(v)=\frac{p}{\eta}\mathbb E
                     \frac{{\bf1}_{j>t}{\bf1}_{v\in X}}{j|X|}.
$$
These are decreasing in $t$ pointwise. Each union at depth $t$ receives more than one unit. Consequently
$$
 D(t)\le\sum_v y_t(v),\qquad
 \boxed{\displaystyle\sum_{H_0\le t\le p/2} D(t)
          \le \frac p\eta\,\mathbb E
                    \frac{(j-H_0)_+}{j}\le\frac p\eta .}             \tag{4}
$$
Only integer levels are used. Also each atom at level $t$ is at most $64/(\eta(t+1))$. No layout at $\lfloor p/2\rfloor$ is possible, since (3) would have zero left side. Thus (2) and monotonicity prove (1) through $p$. This last observation also follows by using a single such layout on every copy.

In particular for **any disjoint family** $J_i\subseteq A$, possibly with different prices,
$$
             \sum_i(\min(p,f(J_i))-H_0+1)_+\le O_a(p).
$$
The law itself gives more than a total. At any level with $D(t)>0$ it satisfies
$$
           \Pr\{t<j\le 2p/(\eta D(t))\}
                    \ \ge\ \frac{\eta(t+1)D(t)}{2p}.
$$
Indeed the contribution of larger $j$ to $\mathbb E[{\bf1}_{j>t}/j]$ is at most $\eta D(t)/(2p)$. Hence efficient packings at widely separated depths demand simultaneous probability mass on different ranges of actual deficits.

## 4. Charging guards anywhere in the original remainder

The proof of (3) can use layouts on the entire graph. At a site take **any** safe row $J$ in $H$, using its own singleton and pair blockers in $H[J]$. Its price must be at least the depth of its copy. On edges of $F$ require disjoint rows. Choose a set $T_J\subseteq A$ containing $A\cap J$ so that $A-T_J$ is anticomplete to $J$. Charge only
$$
                       W=\bigcup_{J\text{ in the layout}} T_J .
$$
For an original guard inside $A$ we can still use the old rule with charge $J$ and the frozen list of Section 1, without this anticompleteness requirement. These two site rules may occur in the same layout.

To verify the extension, let $D_v$ now be the sites **charged** at $v\in A$. Permanently attach every assigned guard in full. Add the local minima contacts of $A$ only outside $D_v\cup N_Q(D_v)$. Although $D_v$ itself need not be independent, the permanent attachments at $v$ form an independent subset of it. Points outside $A$ have only permanent attachments. Each site's old neighbours form a safe row by the applicable rule. All guard blockers persist. For the exterior rule the additional contacts are anticomplete to $J$, and at a site not charged for an original isolate of $A$ that isolate stays isolated if added.

For each tested blocker discard all candidate sites charged at either point or adjacent to such a charge. Replace $8\Delta$ by $8(\Delta+1)$ in the frequency cutoff and adjust $\eta,K_a$ accordingly. At most $j/4$ candidates are discarded, since only low-depth copies matter. At every remaining site the required local minima have the same probability as before. This proves (3) simultaneously for both kinds of layouts. In (4) we can now pack **charged sets**, regardless of how often the external parts recur across different layouts.

**A metric consequence.** Let $A=N_H(x)$ with deficit through $x$ at least $p$. For any $q$ other distinct centres $y_i$ at pairwise distance at least three, each of deficit at least $H_0$, take $J_i=N_H(y_i)$. These are disjoint, and their own prices equal their deficits by insertion. Take
$$
             T_i=A\cap (J_i\cup N_H(J_i)).
$$
Then for every permitted payment $Z$ at least $\lfloor p/32\rfloor$ points of $(\bigcup_i T_i)-Z$ must occur in **one** eligible record as representatives of disjoint blockers. Indeed use the law concentrated on this single layout in the proof of Section 2. All points of its record with positive inclusion probability belong to the charged set. In particular
$$
               \left|\bigcup_i T_i\right|\ge
                         \lfloor p/32\rfloor +m-k-1
$$
in a maximum-order first failure, by spending as much of $m-k-1$ as possible there. These points are first steps of walks of length at most three from $x$ to some $y_i$. For centres at distance at least three from $x$ the walks are paths. No claim of internally disjoint paths is needed. If some $y_i$ is closer, the walk wording allows backtracking.

Consequently all centres of deficit at least $H_0$ outside the radius-three ball of $x$ are covered by fewer than $q$ radius-two balls, by maximal packing. The stronger charged-set statement uses the particular contacts of $H$, even inside this radius. The constants in this section are for fixed $a,F$.

## 5. A separation using nested partitions

Here the profile gives any fixed linear gain, even though each single-level quantity $tD(t)$ is $o(p)$ and **every one disjoint family has total price at most $p$**. Thus using different packings on the same contacts is essential to the separation.

Take $p$ large, $h_0=\lceil\log^2 p\rceil$ and $h_i=2^ih_0$ through the largest index $l$ with $h_l\le p^{1/3}$. Take $n_0$ the largest power of two at most $p/(h_0\sqrt{\log p})$. Start with $n_0$ disjoint blocks of $M=4p^2$ independent contacts each. Pair the blocks at each step, forming their unions at the next level. Thus at level $i$ there are $n_i=n_0/2^i$ blocks of size $M_i=2^iM$. Even $n_l$ tends to infinity. Write $A$ for the whole row of order $N=n_0M$.

Prescribe the following traces $(T,d)$.

1. Take **all** choices of $p$ points per level-zero block at deficit zero.
2. For each $1\le i\le l$ take all choices of $p$ points per level-$i$ block at deficit $h_{i-1}$.
3. Take any $p-h_l$ points from any one level-zero block at deficit $h_l$.

Use the [selector realization](GuardPacking.md#5-an-upper-bound-on-any-attachment-and-a-sharpness-family). For each trace introduce $N-|T|-d$ independent selectors seeing $A-T$. Each pair of selectors from different groups gets a separate three-edge path. At cap $N$ plus the number of paths,
$$
                f(J)=\min\left(|J|,\min_{(T,d)}(d+|J\cap T|)\right).
$$
This follows by dropping conflicting selectors to refund interior path points until at most one group is used. Thus $f(A)=p$. Each level-$i$ block has price $h_i$. Every trace of lower deficit takes at least $p$ points there, and a trace at that deficit can avoid the block by using its sibling, or a different initial block for $i=l$.

At $h_{i-1}<t\le h_i$ (use lower endpoint zero for $i=0$), each guard must miss fewer than $p$ contacts in some level-$i$ block. Otherwise a trace of the preceding deficit avoids it. Two disjoint guards cannot use the same such block. Thus $P(t)=n_i$. For $t>h_l$ through $p$ every guard misses fewer than $p$ points in **every** initial block by the third test, so $P(t)=1$ and $D(t)=0$.

In a family of disjoint positive-price rows any row above $h_l$ therefore stands alone. Otherwise assign each row one block at its price level as just described. These blocks cannot nest, since even the smaller one has more than $2p$ points. Their sets of initial blocks are disjoint and each assigned level-$i$ block pays at most $2^i h_0$. The total is at most $n_0h_0=o(p)$.

In the lower ranges any layout union contains more than $M_i-p$ points in some level-$i$ block. Charging the total vertex capacities gives $D(t)\le N/(M_i-p)\le2n_i$. Hence
$$
 \max_{1\le t\le p}tD(t)=O(p/\sqrt{\log p}),\qquad
 \sum_{H_0\le t\le p/2}D(t)=\Omega_F(p\sqrt{\log p}).
$$
For the latter use (2) on the upper halves of the dyadic intervals. There are $\Theta(\log p)$ such intervals and $H_0=O_a(\log p)$ since $B=N$. Equivalently no one-level layout law satisfies the small inclusion bound of GuardPacking for large $p$, since scaling such a law would give $tD(t)\ge p/\eta$. The sum forces recovery of $\lceil ap\rceil$ sites by the proof with $Z=\varnothing$.

For comparison, [layering](LayeredRecovery.md) within this row gives at most $p+M_{\rm tf}(h_l)=p+o(p)$ sites, where $M_{\rm tf}$ is triangle-free Ramsey order. All levels through $h_l$ together have independence budget at most $h_l$. Above it no two successful rows are disjoint. Nor can two prices above $h_l$ have positive private avoidance prices, since the private portions can be avoided by a zero-deficit trace.

The example lies below Ramsey order. The argument does not force a deep row or divergent packing profile in an actual first failure. [Finite checks](guard_profile.py) exercise the cumulative reservation bound and the nested profile. This is a paper theorem.
