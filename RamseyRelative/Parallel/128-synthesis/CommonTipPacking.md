# Keeping the tips disjoint in one near-maximum

The exterior supports of [WholeGroups](WholeGroups.md) were
disjoint in a batch, but one vertex could still supply all the
tips. Here we select the pool as well. The resulting single
selection has disjoint certificates **including their tips**
across pairs. The proof pays for a preliminary deletion at the
smaller-cap price. It works even when many of the deleted
pivots themselves were tips of the same edge.

## 1. Statement

Use a least failure of order $n>M(C)$ and safe cap $C$.
Safety excludes triangles and edges without a common neighbour.
Write $M(c)$ for maximum triangle-free order at independence
number at most $c$. No maximum-order or mark tie is needed.
Fix $\delta>0$ and any region $R$ of at least $\delta n$
vertices. For all sufficiently large $C$ there exist

* a preliminary deletion $Y$,
* an even independent pool $P\subseteq R-Y$ of size
  $p=\Theta_\delta(C/\log C)$,
* an integer $k=\Omega_\delta(C/\log^4 C)$,

with the following property. For **every** further deletion
$Z$ of at most $k$ points outside $Y\cup P$, the graph
$$
                    H=G-(Y\cup P\cup Z)
$$
has an intrinsically safe set $T$ of size at least
$C-\lfloor p/8\rfloor+1$. For **every such set** and every
prescribed pairing of $P$, at least $\lfloor k/3\rfloor$
whole pairs have certificates as follows.

Each pair is saturated under every projection by at most
three original blockers on at most four points of $T$.
Each triangular blocker has an actual supporting tip for
its opposite edge in $H-T$. All the resources, including
these tips, are disjoint **between** the chosen pairs. Tips
within one pair may coincide. Thus for a region whose
vertices have no bare neighbours, one obtains this many
vertex-disjoint induced diamonds with spines in one $T$,
by using just one blocker per pair. The pivot and the
exterior tip are nonadjacent by four-clique exclusion.

Only the Ramsey growth estimate
$M(j)=\Theta(j^2/\log(j+2))$ for positive $j$ from
[RankLoss](RankLoss.md) is needed for the scales.
Neighbourhoods are safe, so the maximum degree is at most
$C$. Deleting a closed neighbourhood leaves cap at most
$C-1$ by returning its centre. Hence
$M(C)<n\le C+1+M(C-1)$ by smaller-cap comparison.

## 2. Prepaying sets of tips

Let $p$ be the largest even integer at most $\delta n/(32C)$,
$l=\lfloor p/8\rfloor$, and put
$$
 y=\left\lfloor\min(\delta n/4,M(l)/4)\right\rfloor,\qquad
 B=4nC/y=O_\delta(C\log^2 C).
$$
In a current induced remainder write $L_e$ for the set of
tips of an edge $e$. For a set $U$ count edges having at
least one tip in $U$ and **exactly** $r$ tips outside $U$.
If for any $r\ge1$ and $U$ the count exceeds
$Br^2|U|$, delete $U$ and repeat.

This costs at most $y$ vertices. Charge each counted edge
$1/r^2$ at that step. After payment its surviving tip count
is $r$ or the edge is gone. On the next charge its new
value of $r$ must be strictly smaller. Thus an edge pays
less than two over the entire process. There are at most
$nC/2$ original edges and the total charge exceeds $B$
times the number deleted whenever a step occurs.

Freeze the resulting graph $K=G-Y$. All $L_e$ below are
computed in $K$. The simultaneous bound
$$
 \#\{e:L_e\cap U\ne\varnothing,\ |L_e-U|=r\}
             \le Br^2|U|                                        \tag{1}
$$
holds even for sets $U$ chosen after seeing the pool.

## 3. Sampling and closing the pool

Sample $X\subseteq R-Y$ independently with probability
$\rho=1/(4C)$. Put
$$
 h=\lfloor c_\delta C/\log^3 C\rfloor,\qquad
 k=\lfloor h/(8\log n)\rfloor
$$
with a sufficiently small fixed positive $c_\delta$.
In particular $\rho Bh\le p/1000$, $h=o(p)$ and
$Bh\rho^2=o(1)$. We show that with probability tending to
one, for every set $U_0$ of size at most $2k$, fewer than
$p/40$ distinct $x\in X-U_0$ occur on edges satisfying
$$
 x\in L_e,\qquad L_e\cap U_0\ne\varnothing,\qquad
                       L_e\subseteq U_0\cup X .                   \tag{2}
$$

First, for every $|U|\le h$, the set of possible sole tips
outside $U$ on edges meeting $U$ in a tip has size at most
$Bh$ by (1). With high probability fewer than $p/80$ of
them are sampled, simultaneously. Indeed for fixed $U$ the
probability of at least $j=\lceil p/80\rceil$ is at most
$(e\rho Bh/j)^j$ by a union bound over $j$ points. Summing
over at most $n^{h+1}$ choices still gives $o(1)$ since
$h\log n=o(p)$.

The more delicate case is several sampled tips on one edge.
Starting at $U_0$, whenever an edge has a tip in the current
$U$ and $L_e-U$ consists of $r\ge2$ sampled points, absorb
**all** these points into $U$. With high probability no such
sequence from any permitted start reaches size $h$.

For the proof enumerate abstract sequences, stopping at the
first crossing of $h$. At every proper prefix there are at
most $Bhr^2$ choices for the next edge at size $r$. Each
fixed sequence requires disjoint batches of sampled points,
so the probability is at most $\rho^{\sum r}$. No conditional
independence after inspecting failed choices is used. Weight
each step additionally by $\exp(r)$. The total extension
factor is bounded by
$$
                 Bh\sum_{r\ge2}r^2(e\rho)^r=o(1).
$$
Thus the weighted sum over all positive lengths from one
start is at most one for large $C$. Crossing costs weight at
least $\exp(h-2k)$, so a union bound over the at most
$n^{2k+1}$ starts gives $o(1)$. This also covers overshoots.

At termination every edge in (2) has at most one tip outside
the final $U$. The inside contributes at most $h$ points,
the outside fewer than $p/80$. This proves the claim. It
persists on replacing $X$ by any subset.

Finally the mean sample size $\mu$ is at least $3\delta n/(16C)$.
With high probability the size is at least $\mu/2$, and
the expected number of induced edges is at most $\mu/8$ by
the degree bound. With positive probability all the preceding
properties hold and there are at most $\mu/4$ induced edges.
Remove one endpoint per edge and trim to $p\le\mu/4$. This
gives the required independent $P$. In particular (2) holds
with $P$ replacing $X$.

## 4. Converting a collision into a paid deletion test

The common bill obeys
$$
 |Y|+p+k < M(l) < n-M(C-l),
$$
the last inequality by disjoint union of Ramsey extremizers.
Thus absence of the stated selection after **any** allowed
$Z$ gives a smaller-cap contradiction on $H$ itself.

Fix one such $T$ and a pairing. By WholeGroups (1) there
are at least $(p/2-l+1)/5\ge3p/40$ whole pair certificates
on mutually disjoint subsets of $T$. Each uses at most
three records. Take a maximal subfamily simultaneously
assignable tips disjoint across pairs. If its size is less
than $\lfloor k/3\rfloor$, let $U_0$ consist of $Z$ and
all assigned tips. Thus $|U_0|\le 2k$.

Every unchosen pair has a triangular record for which all
surviving tips are used. Otherwise choose one unused tip for
each such record in that pair, permitting repetitions inside
the pair. Its opposite edge $e$ has at least one surviving tip
by intrinsic safety, all outside $T$. In $K$ every tip of
$e$ lies in $U_0\cup P$ and at least one lies in $U_0$.
The pivot of the record is an $x$ as in (2), distinct for
each unchosen pair. There are more than $p/40$ such pairs
for large $C$, impossible. This proves the assertion.

## 5. A selection-dependent support test for the same cap drop

Here is another way to use (2). Only $Y,P,Z$ are physically
deleted. Given **any** intrinsically safe $T$ of $H$, choose
a set $U\subseteq V(H)-T$ of at most $k$ tips **after** seeing
$T$. Ignore the pair blockers on $T$ whose opposite edge has
no tip left in $H-U$. Keep all original bare blockers. Even
though $T$ may now be unsafe in $H-U$, compute the best net
return $g^U_T$ against these reduced lists: choose $A\subseteq P$
and $D\subseteq T$ maximizing $|A|-|D|$ with $D$ meeting all
remaining blockers of $A$ on $T$. Then
$$
             g^U_T\le C-|T|+\lfloor p/40\rfloor .                \tag{3}
$$
Indeed every pivot touched by an ignored blocker occurs in
(2) with $U_0=Z\cup U$. Discard just those pivots from the
proposed return. All other original conflicts are covered,
so the remaining return is valid in $G$ against $T-D$.
There is no use of safety in the virtually pruned graph.

Consequently to prove the paid rank drop on this opening
it suffices, on every intrinsic $(C-l+1)$-selection, to
find such a virtual tip set and net return at least
$l+\lfloor p/40\rfloor$. The same $H$ then has cap at most
$C-l$. This is a uniform tolerance for ignoring supports.
It does not give permission to combine individually chosen
tip sets of total size above $k$.

The argument actually protects any list on distinct pivots
of supported edges in $T$ against concentration on this
scale. It uses no assumption that those edges were selected
independently of $P$. The remaining gap is to exploit the
disjoint diamonds or bare contacts to make an affordable
opening fail in a first failure. The statement is conditional
on the existence of that failure and gives no new finite
threshold.

[Checks](common_tip_packing.py) exercise the charging invariant,
multi-tip absorption and the conversion on actual graphs.
