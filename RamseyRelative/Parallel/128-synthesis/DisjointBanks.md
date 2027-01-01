# Disjoint witness pairs and a common test for replacement blockers

There are two separate operations here. The first removes reverse
interference in [PrivateBanks](PrivateBanks.md) by allowing the
centre and the region to change. Even the **whole witness unions**
are disjoint across rounds. The second tests the resulting lists
on one graph of the original order problem. It can test much
larger lists than the path records alone.

Write $M(s)$ for maximum triangle-free order at independence at
most $s$. Use $M(0)=0$. In a four-clique-free graph $G$ of safe
rank $C$ and order $n$, safety avoids original bare edges and
triangles. Every neighbourhood is safe, so degrees are at most $C$.
We use the [Ramsey growth bounds](RankLoss.md) from the comparison
programme. There is no assumption on individual jumps.

## 1. A bank without reverse interference

Suppose $n>M(C)$ at the least failing cap. Fix integers $m,b\ge1$.
We obtain $m$ pairs of witnesses, each in its own region, whenever
$$
 K=(m-1)[2C+(9+2b)(C+1)]+4C<n.                                \tag{1}
$$
For each pair there is a centre $x$, two nonadjacent neighbours
$p,q$ and frozen regional maxima $S,T$ missing $x$ and taking
respectively just $p$ and just $q$ of the pair. They have the
odd alternating path and first, second and last source cliques
of PrivateBanks §2. Each maximum has size at least $C-d$, where
$d$ is the largest $j\le C$ with $M(j)\le K$.

At $p$ consider the entire list of original blockers in $T$,
namely bare neighbour singletons and pairs completing a triangle
at $p$. Choose up to $b$ blockers, beginning with the one from
the first path clique **if it lies in $T$**. Reserve the union
of the chosen blockers, the centre and the three path cliques.
The full lists of distinct blockers need not be disjoint within
one round. Alternatively take a maximal disjoint list stopping
at $b$. The choices can be made after the witnesses are known.

* The $S\cup T$ are pairwise disjoint across rounds.
* The reserved sets are mutually anticomplete, and every
  reservation except the centre belongs to its witness union.
  Each centre also avoids all other witness unions.
* Thus either side of every pair avoids every other reservation,
  in both time directions. The second-edge incidence matrix from
  PrivateBanks is now the identity after ordering by ownership.

Indeed delete all earlier witness unions and the closed neighbourhoods
of all earlier reservations. On the remaining set maximize
$|U|-4s(U)$, where $s$ uses the original frozen conflicts.
Comparing with the whole remainder shows that at most $4C$
additional points were lost. Comparison with $U-Y$ shows that
deleting at most three points cannot lower $s(U)$. Thus $U$ is
nonempty and any centre in $U$ gives one round of PrivateBanks
with $w=4$. A blocker at $p$ in $T$ exists by maximality in $U$.
If $s(U)=C-j<C$, then
$$
                M(j)<n-M(C-j)\le n-|U|\le K
$$
by disjoint union and smaller-cap comparison. This proves (1)
and all the separation assertions. A centre can even be selected
from any specified pool of more than $K$ points in that round.

In particular $mb=o(C/\log C)$ gives $d=O(\sqrt{K\log(2+K)})=o(C)$.
The bank uses regional maxima and changing centres. It gives
no improved bound for the original fixed-centre problem.

## 2. The common order test

Now take **any** independent opening $P=\{p_1,\ldots,p_m\}$ in
$G$. At each pivot prescribe any list of actual blockers off $P$.
Let $R_i$ be their union. Assume the rows are disjoint and mutually
anticomplete. They are safe since $R_i\subseteq N_G(p_i)$.
The bank in §1 qualifies. Further blockers can be added wherever
these conditions persist. Allow any additional common deletion
$Y$ outside $P$, with $|Y|\le m$. Put $W=V(G)-(P\cup Y)$.

There exist absolute constants $A,\gamma>0$ with the following
alternative for all sufficiently large $m$. Put
$s=\lceil A\sqrt{m\log m}\rceil$. Either one can install more
than $2m$ sites on $G[W]$ at cap $C$, or a **single** originally
safe $F\subseteq W$ of deficit $a=C-|F|<s$ misses every listed
blocker at each of a common set of pivots and supplies at least
$$
             \gamma\max\{s,M(a+1)\}                               \tag{2}
$$
pairwise vertex-disjoint original forbidden cliques in $P\cup F$.
Each consists of a distinct such pivot adjoined to a fresh blocker
in $F$. Missing a blocker means failing to contain it in full.
Each fresh blocker uses a point outside its pivot's entire row.

At maximum order the second outcome is compulsory after every
allowed $Y$. In particular if $a=\Omega(s)$ then the number is
$\Omega(m)$, while even at $a=0$ the lower bound grows like
$\sqrt{m\log m}$. There is no multiplication of independent
single-pivot existence statements.

### Finite template calculation

Take a triangle-free graph $H$ with $\alpha(H)\le s$, a site
subset $V_0$ and a sequence of $m$ labels in $V(H)$, allowing
repetitions. Labels are just names. A site can itself be a label.
Write $D(J)$ for indices whose labels are adjacent in $H$ to
at least one member of $J\subseteq V_0$. Install $H[V_0]$ and
join site $v$ to all surviving row points for $i\in D(\{v\})$.

Adjacent sites have disjoint rows, since a common label would
give a triangle. Site edges stay bare. Every installed row is
triangle-free with no originally bare internal edge. Thus the
output is four-clique-free and no original bare edge gains a
tip. A selected site precludes every listed blocker of each
tested pivot. A singleton is isolated throughout the row union
since it was bare at its pivot. Its site contact remains bare.
A selected pair would complete a triangle with the site.

If the cap fails, the excess has old part $F$ originally safe
and nonempty independent sites $J$ of size $j>a$. For each
$i\in D(J)$ list all actual blockers at $p_i$ contained in $F$.
Each has a point outside $R_i$, since any internal edge in that
row also forms a triangle with the site, and any bare neighbour
there would have been listed as a singleton. Project each blocker
to any one of its points. The resulting bipartite graph from the
tested pivots to $F$ has matching size at least
$$
                          |D(J)|-a.                                \tag{3}
$$
A smaller vertex cover would allow insertion of all uncovered
tested pivots after removing the covered points of $F$, exceeding
$C$ by independence of the pivots. This works even if we insist
on projecting outside the respective rows.

For **whole** blockers, a maximal packing of the cliques has
size at least $(|D(J)|-a)/3$. Otherwise their union is a cover
too small for the same insertion argument, now on the unprojected
cliques. The common cover may itself include pivots. The finite
inequalities apply to every actual template without asymptotics.

### A template with many tests even for a single site

Choose $A$ large so $6m\le N=M(s)\le K_0m$ for an absolute
$K_0$. Let $H$ be an extremizer. There is an absolute $\eta>0$
such that more than $2m$ vertices have degree at least $\eta s$.
Here is an elementary justification to avoid any degree regularity
assumption. A triangle-free graph of maximum degree at most $D$
for large $D$ has independence number at least
$|V|\log_2 D/(16D)$. Choose a uniform independent set. Condition
outside a closed neighbourhood. If $z$ neighbours remain free,
the centre has probability $1/(1+2^z)$ and the expected number of
selected neighbours is $z2^{z-1}/(1+2^z)$. The first term scaled
by $D$, plus the second, is at least $(\log_2 D)/8$ by splitting
at $z=(\log_2 D)/2$. Sum over centres and count each selected
point at most $2D$ times. Applied inside the low-degree set with
$D=\lceil\eta s\rceil$, this bounds its size by
$16Ds/\log_2 D<3m$ for sufficiently small fixed $\eta$.

Use the high-degree vertices as $V_0$. For every nonempty
independent $J\subseteq V_0$,
$$
 |N_H(J)|\ge\max\{\eta s,\ M(s)-M(s-j)-j\}
            \ge\max\{\eta s,\ M(j)-j\}.                            \tag{4}
$$
Indeed delete $J$ and its neighbours and apply the independence
bound on the remainder. The last step is disjoint union.

Draw the $m$ labels independently uniformly on $H$. With positive
probability every single site tests at least $\lambda s$ indices,
where $\lambda=\eta/(2K_0)$. This follows by the binomial lower
tail and a union bound over $N$ sites. For every $j$ for which
$M(j)\ge s$, require every independent $j$-set in $V_0$ to
test at least $M(j)/(4K_0)$ indices. By (4) and the same
binomial lower tail this fails at size $j$ with probability
at most
$$
             N^j\exp(-c_0 M(j))
$$
for an absolute $c_0>0$, since $M(j)-j\ge M(j)/2$. This sums
to $o(1)$ as $j\gg\log^2 m$ there by Ramsey growth, and
$M(j)/j\gg\log m$. We may therefore use both estimates at once.
For $M(j)\ge s$ the subtraction of $a<j$ costs $o(M(j))$
uniformly. For $M(j)<s$ we have $j=o(s)$ and use the single-site
bound. This proves (2) after the factor three for whole cliques.

## 3. What escapes direct deletion

A bounded list size alone would make opening all the rows
attractive. For example deleting $O(m)$ points including all
pivots and all their neighbours leaves rank at most $C-m$
when the pivots are independent. There is no such restriction
on list size in §2. The following control separates the two
specified deletions from the order test.

Use $m$ independent pivots, with one leaf at each. At each
pivot add $m^2$ further neighbours with one private mate each.
Finally take $h=\lfloor\sqrt m\rfloor$ common neighbours of all
pivots, giving each of these its own mate. There are no other
edges. This graph is bipartite with a perfect matching of size
$C=m^3+m+h$. Use the private neighbours including the leaf as
the test at each pivot. Opening just the pivots leaves cap $C$
by taking the leaves and mates. Deleting the pivots and all rows
leaves rank $C-m$ but costs $m^3+2m>M(m)$ for large $m$, so even
a whole disjoint Ramsey extremizer at the freed cap cannot pay.

An old selection of all the common neighbours and all private
mates misses every test and blocks every direct pivot return.
Nevertheless any fresh packing in §2 has size at most $h=o(s)$
because all unlisted blockers come from the common neighbours.
Thus the installation gains order for all sufficiently large $m$.
This is a control for §2 only. It has cheap reductions elsewhere
and is far below first-failure order.

## 4. Consequence and limit

**Disjoint batches.** At maximum order one can take a total
of at least $\lfloor m/4\rfloor$ whole fresh cliques, disjoint
across batches. Every batch has at least $\gamma' s$ cliques
in the sense of (2), with one common selection per batch at
deficit below $s$. Indeed keep opening the original $P$. Veto
the exterior points of all earlier cliques as $Y$ and use only
the unspent indices for label sampling. While below the target
this costs at most $m/2$ exterior points and leaves at least
$3m/4$ indices. In the sampling proof each mean is reduced
by at most a factor $4/3$, so the same proof with a smaller
constant works, without changing $V_0$ or $s$. Take the whole
final batch. No claim is made that all batches share a selection.

For (1) take $b\to\infty$ and $m\to\infty$ with $mb=o(C/\log C)$.
In a maximum-order least failure, applying §2 to the selected
pivots forces a common near-maximum with the fresh packing.
At any pivot where all opposing-witness blockers were listed,
the fresh blocker cannot lie wholly in that opposing witness.
At any pivot where the list was truncated, there were already
at least $b$ choices in that witness. Using all distinct blockers
for the truncation counts choices, while using disjoint blockers
only guarantees maximality of a short list.

The second comparison works for all extra deletions of at most
$m$ points. In particular deleting only the recorded end contacts
can be subsumed by a simple deletion argument when their total
size is small. The important case for the site construction is
large simultaneous tests. Disjointness of the two-witness regions
is **not** needed. It is their selected witness unions that are
disjoint. No proof yet rules out simultaneous fresh blockers with
arbitrary exterior contacts. These are paper arguments.
[Checks](disjoint_banks.py) exercise the finite statements.
