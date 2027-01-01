# Copying after a common support deletion

There is a strict gap between two ways of paying for copies. It
persists when the deletion **does not lower the cap at all**. In
the family below every frozen reweighting has gain at most zero,
whereas deleting even one common tip can enable a linear gain.
The argument uses expansion on an actual graph of contacts made
bare by that deletion.

## 1. Which payment can change the answer?

Let $G$ be four-clique-free of order $n$ and safe rank $C$.
Safety excludes triangles and bare edges (edges without a common
neighbour). Delete $Z$, put $H=G-Z$, and assign positive integer
multiplicities $w$ on $H$. Replace vertices by independent classes
and edges by complete bipartite graphs. This preserves four-clique
exclusion. A selection projects to an intrinsically safe set of
$H$ exactly when it is safe, since the presence of a tip is preserved
for every surviving edge.

For each **original** maximal safe $S$, let $F_S$ have vertex set
$S-Z$ and edges whose nonempty original tip sets lie wholly in $Z$.
Writing $\tau_w$ for minimum vertex cover weight, the exact output
rank is
$$
          \max_S\{ w(S-Z)-\tau_w(F_S)\}.                         \tag{1}
$$
Indeed every projection extends in $G$ to some such $S$, and inside
$S-Z$ the new bare edges are the only remaining constraints. This
is the weighted form of the survival test in [TracePayments](TracePayments.md).
The support deletion is shared across all the rows.

**Correction to the search recommendation in [PooledBanks §4](PooledBanks.md).**
For bonus $h$ on $D$ disjoint from $Z$, use the notation of that
paper, $s=|S\cap D|$, $d=C-|S|$. For every temporary omission $U$
its proposed return satisfies
$$
              |T|+b-C=hs-d-|Z\cap S|.
$$
On a strictly unpaid row the requested return is impossible by the
original cap. The sufficient implication and the obstruction to
availability remain valid. Choosing the cheaper of that return and
direct hits cannot improve the frozen optimum. The separation in
§2 there concerns the restricted single-bank certificate. In (1)
the cover term can actually pay a strictly positive shortfall.

## 2. Expansion that pays in the output

Fix disjoint $Z,D,L$, with $L$ independent in $G$. Use bonus
$h\ge1$ on $D$. Let $F$ consist of any edges on $D$ that
are bare **in $H$**, including edges just stripped of support.
For any intrinsically safe $T$ of $H$ outside $D\cup L$, put
$$
     A_T=\{l\in L:T+l\text{ is safe in }H\},\qquad
     c_T=C-|T|-|A_T|.
$$
All of $A_T$ can enter together, so $c_T\ge0$. For a set $Y$
in $D$ let $B(Y)$ be its neighbours in $L$ by edges bare in $H$.

**Sufficient expansion.** For every such $T$ and every nonempty
independent $Y$ of $F$ with $T\cup Y$ safe in $H$, require
$$
           |B(Y)\cap A_T|+c_T\ \ge\ (h+1)|Y|.                    \tag{2}
$$
Then the order gain is $h|D|-|Z|$ at cap at most $C$. Indeed a
projection with parts $T,Y$ can use at most $|A_T-B(Y)|$ points
of $L$. Counting gives the claim. Triangle conflicts can only lower
that count. The same test works with a different independent $L$
for each $Y$, provided every corresponding $T$ is tested.

Here is a uniform way to certify (2) or force many simultaneous
external blockers. Suppose $D$ has an injection $i\mapsto l_i$
into $L$ with $jl_i$ bare in $H$ whenever $ij\in F$. Put
$\rho=|D|/\alpha(F)\ge h+2$ and suppose every induced subgraph
on $U\subseteq D$ has independence number at least $|U|/\rho$.
It suffices to sample independent sets with marginal probabilities
at least $1/\rho$.
Then
$$
                     |N_F(Y)|\ge(\rho-1)|Y|.
$$
Indeed an independent set outside $Y\cup N_F(Y)$ can accompany
$Y$. Apply the lower bound there and the upper bound on $D$.
For any nonempty triangle-free graph one can obtain these two
bounds on an induced subgraph maximizing order divided by
independence number, with $\rho$ that maximum. The size and the
contact injection still have to qualify.

Thus if $h|D|>|Z|$ at maximum order, some **one** $T,Y$ must block
at least
$$
           (\rho-h-2)|Y|+c_T+1                                   \tag{3}
$$
distinct $l_i$ with $i\in N_F(Y)$. Each has a bare neighbour or a
whole opposite triangle pair in that same $T$, measured in $H$.
Indeed violation of (2) leaves at most $(h+1)|Y|-c_T-1$ of these
points available. The blockers need not be disjoint. If every
$l_i$ has all its $H$-neighbours in $D$, there are no such blockers
and the gain follows unconditionally.

## 3. One obstruction for all choices of contacts

There is a version needing no injection or prescribed independent
layer. Suppose the order of $G$ is maximum among four-clique-free
graphs of cap at most $C$ and $h|D|>|Z|$. In $H$ choose an
intrinsically safe $S$ of maximum weight, breaking ties by fewest
labels. Then $w(S)>C$ and $Y=S\cap D$ is nonempty.

For **every** nonempty $P\subseteq Y$ take the union of all
bare neighbourhoods in $H$ of points of $P$. All these neighbours
are outside $S$. Keep a neighbour $x$ if $(S-P)+x$ is safe in
$H$. For any independent set $I$ among the kept neighbours,
$$
 (h+1)|I\cap D|+|I-D|
 \ \le\ (h+1)|P|-\mathbf1_{\{|I\cap D|<|P|\}}.                   \tag{4}
$$
Indeed all can enter together. Equality with the old weight and
fewer labels violates the tie break. In particular for every
$x\in Y$ the **entire** bare neighbourhood is independent, so
after removing just $x$ there is either at most one available
alternative label and no ordinary point when that label exists,
or at most $h$ ordinary points and no label. Every other neighbour
has an actual blocker in $S-x$. This includes all newly bare
contacts, without choosing between their original support sets.

For $P=Y$, among any independent ordinary neighbours at most
$(h+1)|Y|-1$ are free against the very same $S-Y$. In particular
all injections in §2 must face this one exterior. For any fixed
$L$ take $T=S-(D\cup L)$. The excess itself violates (2) by
counting its selected points of $L$, giving (3) with the extra
slack as stated. For the indexed neighbours of $Y$ the blockers
in $S-Y$ cannot use $L$, by independence of $L$.

This gives a sufficient way to use shared support deletions.
If for every intrinsically safe nonempty label choice $Y$ and
compatible exterior $S-Y$ one subset $P$ admits a violation
of (4), the proposed copies pay. It suffices to check potential
excesses. The obstruction concerns the same optimized selection
for all subsets. It does not assert that a common deletion
clearing the blockers exists.

## 4. An unbounded separation with no rank drop

Take any triangle-free $F$ on $N$ vertices satisfying the two
independence bounds above with $\rho\ge h+2$. Assume no isolates.
Use two indexed layers $D,L$ of size $N$, putting $F$ on $D$ and
joining $j$ to $l_i$ exactly for $ij\in F$. Add independent sets
$Z,P$ of the same size $t$, where $1\le t<hN$. Join $Z$ completely
to $D$ and $P$. There are no other edges.

The only triangles consist of a $D$-edge and a tip in $Z$, so
there is no four-clique. In particular all $D,L$ contacts are bare.
The two layers have a perfect matching across them. For any
$X\subseteq D$ put $I=X-N_F(X)$ (open neighbourhood union).
Then $I$ is independent, $N_F(I)$ avoids $X$, and $N_F(X)$
contains both $X-I$ and $N_F(I)$. Expansion gives Hall's condition.
Together with a matching from $Z$ to $P$ this bounds the original
cap by $N+t$. Both
$$
                       D\cup P,\qquad L\cup Z
$$
are safe and partition the vertices. Thus $C=N+t$, and **any**
nonnegative weights satisfying all original safe-set constraints
sum to at most $2C=n$, even with arbitrary zeros.

Delete $Z$. The set $L\cup P$ still attains $C$. Every edge of
$F$ is now bare. The last case of §2 applies, giving order
$2C+hN-t$ at exactly the same cap. On the original maximum
$D\cup P$ the direct hits are zero. The new cover weight there
is $(h+1)(N-\alpha(F))$, at least $hN$. All these edges lost the
very same tips. The other rows are handled simultaneously by (2).

For an explicit family take $h=1$ and the graph on the even subsets
of a five-set, adjacent at symmetric difference four. It is
triangle-free since two distinct four-sets differ in two places.
Translate an independent set to contain the empty set. The other
members are pairwise intersecting two-sets, at most four (a star
or contained in a triangle). A full star gives equality. Uniform
translations give marginal $5/16$. Replace each vertex by $a$
independent twins. The same bounds hold with $\rho=16/5$ by
projection and lifting. Hence $N=16a$, and the gain is $16a-t$.
One may take $t=1$, or $t=8a$ for growing minimum degree.

This control lies below Ramsey order for large $a$ already by
disjoint pentagons. It separates the mechanisms, without asserting
that the required contacts exist in a maximum-order failure. In
particular high disagreement degree alone gives neither the common
tip sets nor the cross-layer adjacency used in §2. The remaining
problem is to find a common deletion and enough expansion against
**every** compatible exterior, or bypass the simultaneous blockers
in (3). No claim about the general comparison follows from the
control.

[Checks](support_expansion.py) compare (1) with direct ranks, check
the expansion implication and verify the base construction.
