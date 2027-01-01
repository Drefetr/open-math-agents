# Private maxima with physically disjoint conflict records

The global test of [ExchangeVotes §4](ExchangeVotes.md) could charge
a forbidden clique in the exterior repeatedly. At Ramsey order one
can instead force a **single list** of private witnesses with disjoint
original cliques. The price is that the transversal can shrink after
each deletion. There is still a common set of pivot labels and the
witnesses are private against that whole set. The proof also
reserves both end contacts of each alternating path from one
prescribed neighbourhood.

## 1. A finite statement at a specified vertex

In a four-clique-free graph fix a region $U$. Write $s$ for rank
avoiding the original forbidden cliques, namely bare edges and
triangles, even after vertices are removed. Suppose $s(U)=c$ and
$$
          s(U-Y)=c\qquad (|Y|<w) .                                  \tag{1}
$$
Here $w>0$ may be real. Fix **any** $x\in U$, and an initial
exclusion $Z\subseteq U-\{x\}$. Write $L=N_G(x)\cap U$.
For every positive integer $m$ with
$$
                     |Z|+8(m-1)+3<w                               \tag{2}
$$
there are $m$ pairs $p_i,q_i$ of distinct labels from $L-Z$,
all $2m$ labels distinct. Each pair is nonadjacent. Write $P$
for their union. For each $p\in P$ there is a frozen maximum
$E_p$ of $U$ avoiding $Z\cup\{x\}$, with
$$
                          E_p\cap P=\{p\}.
$$
For each pair put $S=E_{p_i}, T=E_{q_i}$. There is a simple odd
path from $p_i$ to $q_i$, alternating between $S-T$ and $T-S$.
Each path edge has its own distinct original forbidden clique in
$S\cup T$ containing it. Each clique meets the two differences.
The path avoids all other labels and has at least three edges.

**Reserve the first, second and last path edges together with
their full cliques.** These records use at most eight points each
and are pairwise vertex-disjoint. In particular the second clique

* avoids **all** of $P$ and is an actual exterior conflict,
* has one specified vertex exclusive to each of $S,T$, and
* contains at least one point outside $N_G[x]$, by safety of $L$.

Every later maximum avoids every earlier record, including the
listed triangle tips. One can decide after seeing a path to spend more of
it, debiting the actual number of reserved points in place of
eight. There is no disjointness claim for unreserved path interiors.

A simultaneous consequence uses the $2m$ endpoints of the second
edges as columns, ordered within each pair by their owning witness.
The incidence matrix of the $2m$ maxima there is block upper
triangular with identity diagonal blocks. Thus it is invertible
over every field **even off the pivot set**. The same is true
on adding further exclusions before any round within the budget.

## 2. A shrinking transversal with protected labels

Let $Y$ contain $Z$, $x$ and all earlier reservations. Use $L-Y$
as an initial transversal of the maxima in $U-Y$. Indeed a maximum
avoiding the whole neighbourhood could add $x$ in the original
region. Thin to an inclusion-minimal transversal $D$. By (1),
$$
                            |D|\ge w-|Y|.
$$
In later rounds start instead from the **previous** $D$ minus
all deleted vertices. This still hits every surviving maximum
because (1) preserves the rank and all tests are frozen. Minimize
again. The sets $D$ are nested. If no transversal of size at most
two suffices, any three of its vertices supply two nonadjacent
ones since $L$ is triangle-free. The bound in (2) gives exactly
the required strict inequality $|Y|+2<w$.

Choose any such pair $p,q$. By minimality each has a private
maximum in $U-Y$ meeting $D$ just there. Use any choices $S,T$.
Earlier maxima avoid both labels by nesting. Every later maximum
avoids both because they will be reserved. This is the reason
privacy persists through all rounds.

Here is the alternating step, related to
[CriticalCycles §1](CriticalCycles.md) but using two safe witnesses
and a vertex transversal. Project every original forbidden clique
inside $S\cup T$ onto one pair across $S-T,T-S$. Such a pair
exists since each input is safe. **Whenever the clique contains
$p$ or $q$, use that point in the projection.** It cannot contain
both by nonadjacency. Collapse repeated edges keeping a source.

The resulting bipartite graph on two shores of size $t=|S-T|$
has a perfect matching. Otherwise a cover of size below $t$
leaves more than $c$ safe points in the union. After removing
$p,q$ it still has a perfect matching on the remaining shores.
Otherwise a cover of size below $t-1$ there leaves at least $c$
safe points avoiding $D$, which is impossible. Here only cliques
avoiding both endpoints need to be covered. We used the bipartite
matching theorem twice on projections of the same two witnesses.

The symmetric difference supplies the path, whose internal edges
have sources missing both pivots by the priority rule. Each source
was projected just once, hence sources on distinct edges are
distinct. The first two cliques have at most five points together
and the last adds at most three. Reserving their union proves
the induction. In particular no outside conflict here needs to
be inferred from a union of three unrelated witnesses.

There is a shorter version if only exterior conflicts matter.
The two $(c-1)$-sets $S-p,T-q$ must differ, since otherwise both
nonadjacent labels could be added together. Their union contains
a forbidden clique since it avoids $D$ and has size at least $c$.
Spend just that clique and both labels. This replaces eight by
five in (2) with the same incidence conclusion, dropping the
reserved path ends.

**What remains a transversal.** At any round the current $D$
plus all earlier deletions hits all original maxima of $U$.
The final labels alone need not do so. In particular the proof
does not assert physical disjointness for an arbitrary bank
chosen on a fixed minimal transversal.

## 3. Supply from the Ramsey price

Let $G$ have order $n>M(C)$ at the least failing cap $C$, with
$M(j)$ the triangle-free Ramsey order at independence at most
$j$. No mark tie-break is needed. Conditions (1) and (2) apply
to $U=V(G)$ with $w=n-M(C-1)$ by smaller-cap comparison, since
intrinsic safety implies frozen safety. This exact-maximum version
depends on the actual jump.

For a uniform scale take the [LinearCore](LinearCore.md) region
maximizing $|U|-w s(U)$. Comparing with $U-Y$ proves (1).
Comparing with the whole graph, and putting $d=C-c$, gives
$$
              n-|U|\le wd,\qquad M(d)<wd\quad(d>0).
$$
The second inequality follows from $|U|\le M(C-d)$ and disjoint
union. By [Ramsey growth](RankLoss.md), $d=O(w\log(2+w))$ for
$w\ge1$. Thus for any fixed small $\epsilon>0$, taking
$w=\epsilon C/\log C$ gives
$$
  c\ge C-O(\epsilon C),\qquad
  |U|\ge n-O(\epsilon^2 C^2/\log C).
$$
At **every** vertex of this same region we obtain
$\Omega_\epsilon(C/\log C)$ physically disjoint records even
after any initial exclusion of size at most $w/2$. The region
is fixed before choosing the vertex or exclusions. Taking
$w=C/(\log C\log\log C)$ instead gives $c=C-o(C)$,
$|U|=n-o(n)$ and $\Omega(w)$ records. The maxima are regional
and use original witnesses. They need not be global maxima.

Equivalently, a failure to continue at a stage with $|Y|+2<w$
would give a deletion of at most $|Y|+2$ dropping the regional
rank, contradicting the defining price. In the whole-graph version
the remainder would already exceed $M(C-1)$ at cap at most $C-1$.

## 4. Why one cannot simply prescribe all witnesses

A variant of [FirstOmissions §3](FirstOmissions.md) illustrates
the difference even for a neighbourhood transversal. Here is the
construction and its verification.

Take two identical sides with $h\ge2$ ports $u_1,\ldots,u_h$ on
each. On each side give one slot edge $L_iR_i$ for $1\le i<h$
with edges $u_iL_i,u_{i+1}R_i$. For $1<i<h$ add a slot edge
$A_iB_i$ and edges $R_{i-1}A_i,B_iL_i$. Join all opposite ports.
Give each opposite pair $i,j$ a private tip $t_{ij}$ adjacent to
both. Add one point $z$ seeing all ports and one point $w_u$ per
port seeing just $u,z$. Finally add independent pivots $p_{ij}$
seeing $t_{ij}$ and a common centre $x$ seeing just the pivots.
No other edges are used.

All triangles use opposite ports with $z$ or their own tip,
or use $z,u,w_u$. The graph is four-clique-free and all slot
contacts and pivot contacts are bare. Write $T$ for all $L,A$
points, all $w_u$, all $t_{ij}$ and $z$. On each side the count
of ports plus occupied slots is at most the slot count plus
one if active, with no bonus if inactive. Indeed between two
successive selected ports a slot must be empty. The main slots
would otherwise start with $R$ and end with $L$, and a switch
from $R$ to $L$ empties its auxiliary slot. For adjacent selected
ports the intervening main slot is empty directly. These gaps
use distinct slots. A single prescribed port permits all slots,
choosing $L$ before its index and $R$ from it onwards, with
$A$ up to its index and $B$ afterwards.

Without $x$ and the pivots the rank is $|T|$. Any active side
costs at least one point among $z$ and the $w_u$ collectively,
and if both are active an extra tip must be missed. With pivots
but no $x$, the tips and pivots together still contribute at
most $h^2$, so the rank is at most $|T|+1$. With $x$ the same
bound follows from the first case and $T+x$ attains it.

The closed neighbourhood of $x$ is a minimal transversal of
these tops. For pivot $p_{ij}$ use just ports $i,j$ on their
respective sides, fill all slots as above, take all $w_u$, omit
$z$, and replace only $t_{ij}$ by its pivot. This is a private
top. It even admits $x$ after erasing $xp_{ij}$. Yet **every**
exterior forbidden clique in the union of the whole bank meets
the ports or slot vertices, only $O(h)$ points for $h^2$ pivots.
Including $T+x$ does not change that bound. Thus no linear
physical packing follows just from the size of a prescribed
minimal neighbourhood transversal. Deleting one pivot and its
two neighbours already drops the rank by at least one by
reinsertion. This host has no large robustness parameter (1)
at full rank and lies below Ramsey order for large $h$.

The unresolved step is to exploit the ordered, physically disjoint
records for a common gain. Later witnesses miss earlier contacts,
but earlier witnesses can still block later returns. The rank
calculation does not certify a common choice of site rows.
[Checks](private_banks.py) exercise the construction and controls.
This is a paper proof.
