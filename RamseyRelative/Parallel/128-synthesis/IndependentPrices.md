# Independent returns from the cost of enforcing them

The list test of [PairPrices §2](PairPrices.md) can pay for its
own independence constraint. A small **total** list bill suffices
for exact independent frequencies, even if some individual lists
are large. For the smaller-cap comparison alone the available
budget can approach the entire pool size. No pair charge remains
in either result.

## 1. The lists and the results

Let $G$ be four-clique-free. Safety excludes triangles and edges
on no triangle. In a pivot pool $U$ write $H=G[U]$ and take any
sufficiently large degree bound $d$ on $H$. For each $i\in U$
take a list $A_i$ of neighbours in $G$ including all its bare
neighbours. For every triangle $ixy$ where $xy$ has another tip
in $G$, list at least one of $x,y$ at $i$. Write
$$
 q_i=1+|A_i|,\qquad E_i=\{i\}\cup(A_i\cap U).
$$
One may take the cheapest lists by vertex cover in the link
restricted to those opposite edges having another tip.
The internal exceptional sets $E_i$ can even omit bare neighbours
(keeping $i$) in the sampling arguments below, since a bare
contact cannot participate in a triangle.

**Cheapest pool.** There is an absolute $K$ with the following
property. Put $L=\lceil K(d+rd/\log d)\rceil$ for integer $r\ge1$.
Let $\mu$ be the average of the cheapest $D$ prices $q_i$ in $U$.
If
$$
             D\ge r\mu+L,                                         \tag{1}
$$
there is an independent $r$-set of total price at most $r\mu$.
At the least failing cap $C$, let $n=|G|>M(C)$ and
$B=n-M(C-r)$ for $r\le C$, where $M(j)$ is the triangle-free
Ramsey order at independence at most $j$. Therefore
$$
       \boxed{B+L\le D\le |U|\quad\Longrightarrow\quad r\mu\ge B.} \tag{2}
$$
We also give a version with a common deletion below.
Compared with [SuccessiveReturns](SuccessiveReturns.md), this
requires a reserve but ignores every uniquely supported opposite
edge, including those with both endpoints outside the pool.

**Prescribed frequencies.** With $K$ sufficiently large, suppose
$D\ge L$, $0\le p_i\le r/D$ and $\sum p_i=r$. If
$$
       \sum_{x\in U}\min\{1,\sum_{i:x\in E_i}p_i\}\le D/1024,       \tag{3}
$$
then one law on **independent** $r$-sets in $H$ has exactly
these marginals. In particular at the least failure
$$
       \boxed{B\le\sum_{x\in V(G)}
          \min\{1,\sum_{i:x\in A_i\cup\{i\}}p_i\}.}                \tag{4}
$$
Thus a full capped bill strictly below $B$ and at most $D/1024$
already pays. The cutoff is sufficient, with no sharpness claim.
Only the internal bill needs the cutoff. In (3) one can use
smaller exceptional sets as in §2.

Indeed for any independent $J$ remove the union of its closed
lists $A_i\cup\{i\}$. Every intrinsically safe selection in the
remainder takes back $J$. A surviving pair completing a triangle
with a pivot would need another tip in the remainder to avoid
being bare. The list condition precludes this. There are no
two-pivot triangles. The remainder thus has rank at most $C-r$,
giving (2) by smaller-cap comparison and (4) by averaging.
No change of the original witnesses during selection is needed.

## 2. Completing without any adjacency

We use [Davies et al., Theorem 1.7 and Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5)
as in [LinearFrequencies §§1–2](LinearFrequencies.md). In particular
there is a law on independent sets with each marginal at least
$\kappa\log d/d$ by separation of nonnegative objectives.
The asymptotic conclusions depend on this preprint.

Let $S$ be independent and $R$ a disjoint reserve of order $m$
in $H$. Suppose each edge of $H[R]$ has at most one common
neighbour in $S$. Then for absolute $K_0,a,b>0$, when
$$
             m\ge K_0d,\qquad |S|\le a m\log d/d,                 \tag{5}
$$
one can retain each member of $S$ with probability at least
$7/8$ while always supplying an independent subset of $R$ of
size at least $b m\log d/d$ anticomplete to all retained members.
In particular the hypothesis holds whenever $R$ misses all
$E_i$ for $i\in S$. Two common neighbours would force each
to list an endpoint of that reserve edge.

Here is the moment argument to check the change in the hypothesis.
Use $\xi=1/64$, $k=\lfloor\log d/(4\log(1/\xi))\rfloor$ and
$\rho=d^{-1/4}$. For $x\in R$ let $B_x=N_H(x)\cap S$.
Keep the pool $X$ with $|B_x|\le k$, of order at least $3m/4$
by incidence counting for small $a$. Omit seeds independently
with probability $\xi$. Sample $x\in X$ if all $B_x$ are omitted
and a private coin of probability $\rho\xi^{-|B_x|}$ succeeds.
The marginal is $\rho$ and on each edge the joint probability is
$$
            \rho^2\xi^{-|B_x\cap B_y|}\le\rho^2/\xi.
$$
Bias by sampled order divided by its mean $\rho|X|$. As in
LinearFrequencies the expected average degree is now at most
$\rho d/\xi$. Each seed survives with biased probability at least
$(1-\xi)(1-d/|X|)$. The biased probabilities of order below
$\xi\rho|X|$ and average degree above $\rho d/\xi^2$ are each
at most $\xi$. Condition away both events. This leaves retention
above $7/8$ for large $K_0$. The average-degree estimate supplies
the asserted independent set in every remaining outcome.
The same proof allows any fixed bound on the common-neighbour
count, changing constants.

## 3. Proof of the cheapest pool theorem

Restrict to the $D$ cheapest. Give vertex $i$ score $\mu-q_i$
and let $P$ be the sum of positive scores. Negative scores
total $-P$. The weighted estimate supplies an independent $S$
of positive points with score at least $\kappa P\log d/d$.
Use the empty set for $P=0$. If $|S|\ge r$, trim and finish.

Discard the union of $E_i$ over $S$ from the reserve candidates,
costing at most $r\mu$. Also discard scores below $-2P/L$,
costing at most $L/2$ points, including when $P=0$.
At least $L/2$ remain. Apply §2 and choose one outcome retaining
at least $7/8$ of the seed score. Trim the independent completion
to reach exactly $r$. Its negative contribution is at most
$2rP/L$. Taking $K$ large ensures (5), enough completion points
and $2r/L\le(7/8)\kappa\log d/d$. The total score is nonnegative.

A common deletion $Z$ works by taking the graph $G-Z$ from
the start, **recomputing** its bare edges and support counts.
Intrinsic safety there implies safety in $G$. The same proof
uses $B-|Z|$ in (2), (4) when positive. Alternatively keep the
original lists, charging $Z$ once and deleting its members from
the lists, with $U$ disjoint from $Z$. The restoration argument
still works directly in $G$. These two conventions need not
give the same prices.

## 4. Proof with prescribed marginals

Take arbitrary real scores $s$ shifted so $\sum p_i s_i=0$.
Write $P=\sum p_i(s_i)_+$ and $Z$ for the internal points of
load at least one in (3). Then
$$
 |Z|+\sum_i p_i|E_i-Z|\le D/1024.
$$
Sample an independent set of positive-score vertices with
marginals $32p_i$ there, using the weighted input and thinning
($32r/D\le\kappa\log d/d$). Split it greedily into groups
of total cost at most $D/8$ each at costs $|E_i-Z|$.
Every cost is at most $d+1\le D/16$, so every closed group
except the last costs at least $D/16$. The expected number of
groups is at most $1+16\cdot32/1024=3/2$.
Expected total score is $32P$. Thus for $P>0$ some possible
group $S$ earns at least $16P$. For $P=0$ take $S$ empty.
This step allows large individual costs to occur together
without assuming independence of their sampling events.

Trim if $|S|\ge r$. Otherwise the points of score at least
$-2P/r$ carry target mass at least $r/2$, hence number at least
$D/2$. Remove $Z$ and the group's exceptional sets, leaving
at least $D/4$ points. Apply §2. Some outcome retains score
at least $14P$, and completion to $r$ costs at most $2P$.
This proves the shifted score inequality for every objective.
Convex separation gives the claimed law.

## 5. Scope at Ramsey order

Take $d=C$ by neighbourhood safety and $D=\Omega(C^2/\log C)$.
For $r=o(C)$ we have $L=o(D)$. Thus (2) tests pools just an
additive $o(n)$ above the Ramsey bill. For a sufficiently small
fixed fraction $r/C$ it still applies whenever $D-B$ is a
prescribed positive fraction of $n$, by [Ramsey growth](RankLoss.md).
Equation (3) can be tested even when (1) fails.
Neither conclusion guarantees an affordable pool for every
first failure. In particular a concentration of expensive
opposite edges with many tips can still obstruct both arguments.

### An unbounded difference at a common target

Use the scale of [PairPrices §4](PairPrices.md). Along an
unbounded sequence let $r=\lfloor C^{2/3}\rfloor$,
$n=M(C)+1$, $B=n-M(C-r)=O(rC/\log C)$. This sequence exists
by telescoping in steps of $r$ recomputed at each cap down
to half the starting cap and using Ramsey growth.
Let $U$ consist of $m=\lfloor C/2\rfloor$ disjoint triangles,
$D=3m$, $p=r/D$. Then $B\ge 1+M(r)\gg D$ with $B/D$ tending
to infinity. Take the other shore of order $n-D$ by trimming a
triangle-free Ramsey extremizer of cap $C$.

Give each pivot a closed price $q_i$ equal to one of the two
nearest rounding choices for $(B-1)/r$, chosen so that
$
        B-1-p < p\sum_i q_i\le B-1.
$
This is possible by rounding the total down. Install $q_i-1$
bare contacts per pivot to the other shore. To do so greedily
pack disjoint independent sets of size $h=\lceil(B-1)/r\rceil$
there until at most $M(h-1)$ points remain. As $h=O(C/\log C)$
there are $\Omega(C)$ sets. Assign them cyclically, one per
pivot, using distinct sets within each triangle and taking the
required number of points in each assigned set. No crossing
triangle forms and reuse is bounded. Both induced shore caps
are at most $C$. The resulting graph has a safe excess, so
this is a test of the formulas only.

The bare neighbours are valid lists. With $d=\lceil C^{1/4}\rceil$
on $H$ we have $L=o(D)$ and the internal bill is $r=o(D)$.
Equation (4) pays with a unit to spare since no exterior point
saturates. In fact the independent law here is elementary.
Sample $r$ distinct triangles uniformly and one uniform point
from each.

At these same diffuse parameters $D=|U|$ forces uniform targets.
In [PairPrices (4)](PairPrices.md) each pivot as a deletion
target incurs at least $p^2$ beyond the pivot bill. Either some
list reaches it at cost at least $p$, or its opposite pair is
still charged. The exterior bare bill cannot decrease. Thus
that formula overspends by at least $r^2/D-1-p$, tending to
infinity, even optimizing its lists. This compares the numerical
bounds with the same targets. Direct use of the independent law
pays on this example without any asymptotic estimate.

[Checks](independent_prices.py) verify the moment correction,
the restoration with frozen and recomputed supports, and the
two optimization conclusions on small controls. They do not
certify asymptotic constants.
