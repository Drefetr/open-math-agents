# Two critical cliques force alternating odd cycles

This gives a simultaneous obstruction at Ramsey order without requiring
supermodularity in [BagAllocation](BagAllocation.md). It localizes the
obstruction to **two** actual witnesses of a single minimal family of
original conflicts. The witnesses need not be safe for omitted conflicts.
The distinction matters for the application to tip classes.

## 1. Thin once, then compare any two incident conflicts

In a four-clique-free graph freeze the bare edges and triangles. For
any vertex deletion $Z$, keep the conflicts disjoint from $Z$. From
these take an inclusion-minimal subfamily $\mathcal F$ preserving the
remaining frozen rank $c$. One can alternatively stop at any minimal
family enforcing an upper bound $c$ provided the survivor order exceeds
$c$ and its frozen rank is at most $c$. In that case the resulting rank
is exactly $c$, since restoring one constraint costs at most one point.

For each $e\in\mathcal F$ there is a $(c+1)$-set containing $e$ and
no other member. Call these its witnesses. For distinct $e,f$ through
$x$, take witnesses $S,T$ respectively minimizing $t=|S-T|$. Write
$$
 B=S\cap T,\qquad L=S-T,\qquad R=T-S.
$$
Here $x\in B$, $|L|=|R|=t$, and both $e\cap L,f\cap R$ are nonempty.
Choose **any** $p\in e\cap L,q\in f\cap R$. For every other member
of $\mathcal F$ contained in $S\cup T$ choose any pair between $L,R$
in that member, possible since neither witness contains it. Let $H$
be the simple bipartite graph of these pairs, keeping a source for
each edge.

**Theorem.** In every such projection,

* $H$ has a perfect matching and so does $H-\{p,q\}$.
* Every nonempty $A\subseteq L-\{p\}$ has $|N_H(A)|>|A|$, and
  symmetrically on $R-\{q\}$. Adding the possibly artificial pair
  $pq$ gives strict expansion on every nonempty proper subset of
  either shore.
* In the original graph there is a simple odd cycle through $x$
  starting along $xp$ and ending along $qx$. The rest is an
  alternating path in $H$, avoiding **all** of $B$. Its edges and
  the two end edges are represented by distinct members of
  $\mathcal F$ inside $S\cup T$.

**Proof.** If a nonempty $A\subseteq L-\{p\}$ has at most $|A|$
neighbours, consider
$$
                  B\cup A\cup(R-N_H(A)).
$$
This has at least $c+1$ points. No projected conflict survives, and
$e$ is missing $p$. It must contain $f$ and has exactly $c+1$ points,
since one deletion suffices to make it safe for $\mathcal F$. It is
an $f$ witness closer to $S$ than $T$ was. This proves strict
expansion, including its reverse by symmetry.

Deleting $p,q$ therefore leaves Hall's condition. In $H+pq$ any proper
nonempty left set containing $p$ either sees the whole right shore or
has a nonempty complementary right set missing $q$, to which reverse
strict expansion applies. This proves the strengthened assertion.
For $t>1$ even deleting the artificial edge leaves ordinary Hall on
proper subsets and every right point still has a neighbour by strict
expansion of singletons in $H+pq$. For $t=1$ the union minus $x$
has size $c+1$, so it must contain another conflict and $pq$ is real.
Finally take the symmetric difference of the two matchings. The
component with endpoints $p,q$ is the desired odd path. Distinct
projected edges have distinct sources since each member contributed
only one pair. No bound on the number of common triangle tips is used.

For two retained triangles on one spine, take either spine endpoint
as $x$. The two tips are forced as $p,q$ and are nonadjacent by
four-clique-freeness. The same path gives two odd cycles of length
at least five and avoids both spine endpoints. Other pairs, in
particular pairs sharing only $x$, may give a three-cycle.

## 2. Localizing the failure of a bag partition

Use the original bags and the price $P$ of
[BagAllocation, §2](BagAllocation.md). For $|Z|<P$, take the first
version of $\mathcal F$ above. Assign each retained conflict to **one**
of its containing bags. At least one surviving point $x$ is incident
to conflicts assigned to different bags.

Indeed otherwise place every incident point in the unique bag used
there and distribute isolated points to allowed bags arbitrarily.
The resulting parts have total local rank exactly $c\le C$, since
no retained conflict crosses. Intrinsically safe sets in each part
avoid every retained conflict there. Smaller-cap comparison and the
endpoint convention $K(C)=n$ now charge at least $P$ deletions.

Thus the theorem forces a cycle using at least two different bags
of sources. In fact fix the core and the assignment after $Z$. Any
set hitting **all** these cycles, allowing all incident pairs assigned
to different bags and all choices of closest witnesses, need not
automatically work after further thinning. For a robust transversal
statement, take instead all simple odd cycles with distinct retained
sources on their edges using multiple bags, irrespective of witnesses.
Their transversal number is at least $P-|Z|$. After further deletions
thin the surviving core to its new rank, which is still at most $C$.
The same partition argument and theorem apply with inherited sources.
This proof does not assume criticality is hereditary.

## 3. Many pairs in the same tip-class partition

Use the extremal graph of [DistanceRecovery](DistanceRecovery.md)
with $n>M(C)$ at its least failure cap $C$. For $Z=\varnothing$
every minimal family preserving rank $C$ covers every original edge
by its members. Otherwise erasing an uncovered edge leaves every
retained constraint in force. A marked erasure strictly reduces marks,
and a bare erasure reduces bare edges without changing marks. Both
are impossible. This argument does **not** make every original
triangle a member.

Partition the graph into parts of size at most $C$. In particular
assign each nominated outsider of [ProtectedPayment](ProtectedPayment.md)
to one of its actual spines. A tip class is independent by
four-clique-freeness and has size at most $C$. Use singleton parts
for any remaining points. The following works for *every* such
partition. Let
$$
 R_*=\min_{\sum a_i\le C}\sum_i (|V_i|-M(a_i))_+ .
$$
For $n=\Theta(C^2/\log C)$ one has $R_*=n-o(n)$ uniformly.
Indeed parts charged more than $\epsilon C$ together keep at most
$C/\epsilon$ points. The rest keep at most
$C\max_{1\le j\le\epsilon C}M(j)/j=O(\epsilon C^2/\log C)$
for fixed $\epsilon>0$ by the same Ramsey growth input as
[ContactBudget](ContactBudget.md). Then let $\epsilon$ decrease.
The following finite inequality needs no asymptotic input.

After **any** $Z$, choose a single minimal family of surviving
conflicts enforcing cap at most $C$ (use the empty family if the
survivor order is at most $C$). Pick one crossing pair per retained
crossing conflict and orient distinct pairs forward in any given
part order. For every integer $h\ge1$, at least
$$
                  (R_*-|Z|-(h-1)C)_+
$$
vertices are tails of at least $h$ distinct pairs. Indeed discard
all such tails and process remaining parts in order. Take an intrinsic
maximum in each residual part, discarding forward neighbours of
selected points. The union avoids every retained conflict, hence
has size at most $C$. Forward discards cost at most $(h-1)C$.
Each part when processed fits its Ramsey order by comparison, or
by $|V_i|\le C\le M(C)$ at cap $C$. This is the argument of
[ContactBudget, §4](ContactBudget.md) with the *thinned* constraints.

Choose one source for each distinct forward pair. Different pairs
have different sources. At each tail, every unordered pair of its
sources now satisfies the theorem. Summing the degree tails gives
at least
$$
       \boxed{\displaystyle
       \sum_{h\ge2}(h-1)(R_*-|Z|-(h-1)C)_+}
$$
distinct pairs of crossing conflicts with alternating certificates.
For $|Z|=o(n)$ this is $\Omega(n^3/C^2)$, all in one core even
after excluding the prescribed near-maxima and exceptional points.
The endpoints used by the alternating path may differ from those
of the counted forward pairs. Witnesses minimize distance **per
pair**, and the bound counts neither distinct cycles nor disjoint
paths. An assigned tip need not keep its nominated triangle in
the minimal family.

## 4. Returning to the original graph without thinning

There is a way to obtain the alternating paths using **original
maxima**. Work before deletions in the same extremizer. At $x$
choose two incident edges $xy,xz$ with $yz$ absent. For $xy$ take
the family of all $(C+1)$-sets in which every original conflict
contains $xy$, and similarly for $xz$. Both families are nonempty
by edge minimality. This allows all original supporting tips when
testing a set. We do not require safety after recomputing bare edges
on erasure. There must be at least one conflict in each set and
none can belong to both lists of exceptions, since $yz$ is absent.

Take closest $S,T$ from these families and use $B,L,R,t$ as in §1.
In particular $S-x,T-x$ are genuine original maxima. For each
conflict in $S$ choose one point of it in $L$ and collect the
points in $P_L$. Make the corresponding choices in $T$ giving
$P_R$. These choices exist by disjointness of the exceptions.
For **all other** original conflicts inside the union project onto
an arbitrary mixed pair as before, giving $H$.

Every projection has a perfect matching. Indeed an independent
set of size $t+1$ in $H$ together with $B-\{x\}$ would be
originally safe of size $C+1$. This gives Hall directly by taking
a deficient left set and all its right non-neighbours. Also
$$
     |N_H(A)|>|A|\qquad(\varnothing\ne A\subseteq L-P_L)
$$
and symmetrically on $R-P_R$. The closer-witness proof of §1
works because the resulting set misses every conflict in $S$,
and every remaining conflict contains $xz$. Removing $x$ again
bounds the size by $C+1$.

For **any** perfect matching, start at all $P_L$ and traverse
matching edges left to right and nonmatching edges right to left.
Some reached right point belongs to $P_R$. Otherwise the reached
right set has all neighbours among its matched partners, contradicting
reverse strict expansion. Thus for some $p\in P_L,q\in P_R$ there
is a simple odd alternating path, and deleting its ends still
leaves a perfect matching by flipping along the path. Closing it
through $x$ uses actual exceptional conflicts in the two witnesses.
All of $B$ is avoided on the path. When $y\notin T,z\notin S$,
take $P_L=\{y\},P_R=\{z\}$. The cycle then uses both prescribed
edges and has length at least five. In general a root may instead
be a supporting tip, and a three-cycle is possible.

Multiple roots can be compulsory. Take edges
$xy,xp,xq,yp,yq,xz,pb,qc,az,ab,ac$ on eight vertices.
Without $x$ the bare matching $pb,qc,az$ bounds rank by four.
With $x$, omit $z$. Taking $a$ excludes $b,c$ and the two
triangles prevent taking $y$ with either tip. Omitting $a$
leaves the matching $pb,qc$ and the same triangles, again giving
cap four. The unique five-point witnesses for $xy$ and $xz$
are respectively $xypqa$ and $xzybc$. Indeed for $xy$ one must
take $a$ to include a tip alongside $y$ at that size, and for
$xz$ the bare $az$ excludes $a$, forcing $y,b,c$.
Both $p,q$ must be roots since $y$ is common. This is a control
for the local hypothesis only.

This holds at the scale of §3. Use the distinct forward contacts
there, even if they were found after discarding $Z$. For $d$
forward neighbours of a tail, at least $\binom d2-d^2/4$ unordered
pairs are nonadjacent by triangle-freeness of the link. Indeed
summing the degree sums on link edges gives at most $d$ times
the edge count, and Cauchy gives the bound. With $R_*=n-o(n)$
and $|Z|=o(n)$, take $h=\lfloor n/(3C)\rfloor$. At least
$n/2$ tails have $d\ge h$ for large $C$. Hence
$\Omega(n^3/C^2)$ distinct two-edge requests have these original
certificates. Only the **requests** avoid $Z$. The original
maxima and paths can meet it.

## 5. Remaining obstruction

The critical-family result excludes a cheap deletion leaving no
mixed-source odd cycles. The original version avoids the problem
of omitted conflicts, at the cost of allowing several possible
roots and using the full graph. The many requests need not supply
different paths or compatible witnesses across requests. In
particular common supporting tips can redirect the paths away
from the forward edges counted in §3. No common profitable deletion
or order gain follows yet.

[Checks](critical_cycles.py) test minimality, closest pairs, mixed
projections, the count and the original multiple-root version on
small controls.
