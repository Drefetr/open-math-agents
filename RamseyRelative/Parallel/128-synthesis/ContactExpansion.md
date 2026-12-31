# Recovering order from sets of exterior contacts

The payments in [CommonOwners](CommonOwners.md) need not be made by the same owners on different selections. We can instead use the **points of the blockers**. Each new site draws several points from each of a list of sets. The points that stop a site can change with the exterior selection. Overlap of the sets and edges between them have an explicit joint cost. Under the test below the result is an actual order gain at unchanged cap.

The construction works for arbitrary contact sets meeting the test. In particular the earlier large independent set hypothesis is unnecessary for the general theorem. Section 3 gives the specialization to actual payments and the surviving obstruction.

## 1. Finite recovery theorem

Let $G$ be four-clique-free of safe cap $C$. After any $k$ deletions let $H$ be the induced remainder. Test safety intrinsically in $H$, forbidding its triangles and bare edges. Fix a triangle-free template $Q$ on $m>k$ sites with independence number at most $b$ and maximum degree $\Delta$. Let $A_1,\ldots,A_q$ be nonempty subsets of $V(H)$, possibly overlapping. Write $n_i=|A_i|$ and $e_{ij}$ for the number of ordered adjacent pairs in $A_i\times A_j$. Take integers $h\ge0,r\ge1,\ell\ge1$.

**Coverage.** For every intrinsically safe $T$ of $H$ of deficit $d=C-|T|<b$, require some $i$ with
$$
                         |A_i-T|\le \ell d+h.                           \tag{1}
$$
It suffices to test inclusion-maximal selections. On passing to a subset the left side increases by at most the increase in deficit.

**Contact cost.** Require
$$
 \max_i r\sum_{j=1}^q
 \frac{e_{ij}+(\Delta+1)|A_i\cap A_j|}{n_i n_j}\le\frac18.          \tag{2}
$$

**Expansion.** Write $t_j=\ell(j-1)+h$, require $t_b<\min_i n_i$, and assume
$$
 \sum_{i=1}^q\sum_{j=1}^b
 \binom mj\binom{n_i}{t_j}\left(\frac{2t_j}{n_i}\right)^{rj}<1 .   \tag{3}
$$
Use zero when $t_j=0$. One can replace $\binom mj$ by the number of independent $j$-sets of $Q$.

Then there is a four-clique-free graph of order $|G|+m-k$ and safe cap at most $C$.

### Deterministic part

For each site $v$ choose a row $R_v$ consisting of $r$ points from each $A_i$. Make every row independent in $H$ and rows of adjacent sites disjoint. Require for every $i$ and every nonempty independent site set $J$,
$$
             \left|A_i\cap\bigcup_{v\in J}R_v\right|\ge \ell(|J|-1)+h+1 .      \tag{4}
$$
Keep $H,Q$ and join sites to their rows. No triangle uses a new site. Consequently all template and contact edges are bare and all old conflicts in $H$ persist. A safe set using sites has exterior part $T$ and independent site part $J$. If $|J|>d$, take any $d+1$ of them. By (4) their rows use at least $\ell d+h+1$ points of the set in (1), so a required bare contact is present. This contradiction proves the cap bound.

In particular a selection need not be hit by every row. It can miss up to its deficit in independent sites. For a fixed emitted graph the same argument works with any directly verified row system satisfying these deterministic conditions.

## 2. Simultaneous choice of the rows

Use independent uniform draws, one variable for each site, list and repetition. For any two distinct variables at one site forbid equality and adjacency. For variables at adjacent sites forbid equality. These are pair events. At every variable the sum of probabilities of incident events is at most the left side of (2), by direct counting, including the other repetitions.

Here is the conditioning estimate in full. Give a pair event $B$ weight $x_B=2\Pr(B)$. For every variable its incident weights sum to at most $1/4$. Events sharing either variable of $B$ therefore have total weight at most $1/2$. Conditional on avoiding any subfamily of other pair events, the probability of $B$ is at most $x_B$. Induct on the conditioning family size. First avoid the events disjoint from the variables of $B$, which leaves its probability unchanged. Then the conditional probability of avoiding the remaining events is at least the product of their $1-x$ factors by induction, hence at least $1/2$. If there are no remaining events use independence directly. This also proves that avoiding all pair events has positive probability, by sequential conditioning.

For any event depending on $s$ variables the same separation bounds its probability after avoiding all pair events by its original probability times $(4/3)^s$. Indeed the product over incident events is at least $(3/4)^s$ by grouping them by a shared variable. For fixed $i,J$ and a fixed $t_j$-subset of $A_i$, the event that all $rj$ corresponding draws land in this subset consequently has conditional probability at most $(2t_j/n_i)^{rj}$. Failure of (4) implies such an event. Now (3) gives a common choice. This proof does not condition separately for different exterior selections.

## 3. Applying the recovery at maximum order

Take $G$ of [maximum order](DistanceRecovery.md) $L(C)>M(C)$ at the least failing cap, and delete any $k\le C$ vertices. Take $m=k+1$ and a triangle-free $Q$ with $b=O(\sqrt{C\log C})$ by [Ramsey growth](RankLoss.md#1-the-price-through-a-vertex), restricting a larger example if needed. Its neighbourhoods are independent, so $\Delta\le b$. Here is a convenient range, with fixed constants
$$
 0\le\theta\le1/6,\quad \sigma\ge0,\qquad 2\theta+\sigma<1/2,\qquad
 h,\ell\le C^\theta,\quad 1\le q\le C^\sigma,\quad r=40(h+\ell).
$$
For sets of sizes between $c C/(r\log^2 C)$ and $C$ with fixed $c>0$, (3) holds for sufficiently large $C$. In fact $2t_j/n_i\le C^{-1/8}$ eventually, since $2\theta\le1/3$. Bounding the two binomial factors by $(2C)^{j+t_j}$, with $j+t_j\le 2(h+\ell)j$, gives a summable bound even after the factor $q$.

### A necessary concentration of original edges

Suppose we are given $q$ sets $B_i$, each contained in an originally safe selection in $H$ and of size at least $c_0 C/\log^2 C$, where $c_0>0$ is fixed. If (1) holds for these sets then **some two distinct sets** satisfy
$$
          e(B_i,B_j)\ \ge\ \frac{|B_i||B_j|}{K r^3 q}              \tag{5}
$$
for an absolute constant $K$, using ordered adjacent pairs as above. This is a statement about edges of the actual graph, with no requirement that they be bare.

To prove it, if a set has induced maximum degree at least $|B_i|/(64r)$, take a largest open neighbourhood inside it as $A_i$. This is independent because $G[B_i]$ is triangle-free. Otherwise keep $A_i=B_i$. Shrinking preserves (1), and the self-edge contribution to (2) is at most $1/64$. The entire intersection contribution is at most
$$
             r q(b+1)/\min_i n_i=o(1)
$$
by $2\theta+\sigma<1/2$. If (5) fails for all distinct sets, the remaining edge contribution is at most $64^2/K$. Take $K=2^{18}$. All conditions would hold and the output would have one extra point, contradicting maximum order. For a single set this proves that coverage itself is impossible.

### Using the simultaneous payments

Delete an independent $I$ of size $C-a$, $a=o(C/\log^2 C)$. For any prescribed intrinsically safe representative $T_i$ in $H$ of deficit below $b$, [CommonOwners, Section 1](CommonOwners.md#1-switching-a-marked-pair) supplies $\Omega(C/\log^2 C)$ distinct owners with two disjoint blockers each, all disjoint on that representative. Intrinsic safety implies original safety. Take $B_i$ to be the points of these blockers, or just one point from each blocker. The choices can differ on every representative. The blockers use original witnesses; the emitted contacts are new bare edges. No old tip is required to survive the deletion.

Thus for **every** such list and choice of blocker sets, either (5) holds or some inclusion-maximal intrinsic $T$ of deficit $d<b$ satisfies
$$
                          |B_i-T|>\ell d+h\qquad\text{for every }i .      \tag{6}
$$
For instance one may take $h=\ell=\lfloor C^{1/8}\rfloor$ and $q\le C^{1/8}$. The required escape then exceeds $(d+1)\lfloor C^{1/8}\rfloor$ points in every set unless a pair satisfies (5). This tests omission of the paid points themselves. A trace can be far from $T_i$ yet covered by its $B_i$. For representatives with no common owners the same row construction still works. The common sample of [CommonOwners, Section 3](CommonOwners.md#3-a-common-comparison-and-its-limit) can also be used in its range, since a maximal disjoint blocker list has at least half the transversal price.

## 4. Comparison with a direct deletion and scope

Take $C=M(b)-1$ for large $b$ and $G=K_{C,C}$. Delete one shore. The independent remaining shore is one set satisfying (1) with $h=0,\ell=1$. Use a triangle-free extremizer of order $C+1$ and independence $b$ for $Q$. Equations (2) and (3) hold for large $b$, giving an order gain. After that same opening a pure deletion followed by disjoint Ramsey recovery at any depth $1\le j\le b$ would have to remove at least $j$ more points and can recover at most $C+1$. It cannot gain order at those depths. Larger depths are unrestricted. This control lies below first-failure order.

The argument proves an actual recovery conditional on a common cover and its contact cost. It does not establish those hypotheses in a first failure. In particular two dense sets can defeat the sufficient test, and low edge density alone gives no bound on the number of sets needed. [Checks](contact_expansion.py) test the row condition, overlap costs and emitted graph. The asymptotic results are paper proofs.
