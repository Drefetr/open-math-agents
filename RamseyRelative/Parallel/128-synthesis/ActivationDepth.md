# One exterior selection must use many contact conflicts

**Main consequence (§6).** At maximum order, open any $m$
independent pivots for sufficiently large $m$. Even with the
initial tests of DisjointBanks protected, one selection at
deficit $O(\sqrt{m\log m})$ uses $\Omega(\sqrt{m\log m})$
disjoint replacement blockers. Each starts a chain of
$\Omega(\sqrt{m\log m})$ distinct entries with private witnesses
at that same scale. A shorter chain of $\Omega((m\log m)^{1/4})$
can use pairwise vertex-disjoint forbidden cliques. The starting
selection is common. The subsequent private witnesses can differ.

In [DisjointBanks](DisjointBanks.md) we could prescribe large
separate lists, but the common selection could bypass every list
via unrelated contacts. Here the lists start with **all** original
blockers. The retained entries have private certificates. We set
aside actual obstructions to installing them together. A failed
installation forces many of those very obstructions to be touched
in one near-maximum, even after an arbitrary veto. No assumption
about disjoint pivot neighbourhoods is needed.

There is a second ingredient. In a triangle-free Ramsey graph we
can arrange that every independent selection of $j$ sites tests
at least a constant times
$$
                       \max\{s,jm/s\},\qquad
                 s=\lceil A\sqrt{m\log m}\rceil .
$$
Here $m$ is the opening size. The term linear in $j$ strengthens
the earlier neighbourhood bound in the intermediate range. It
survives a budget of incompatible pairs within the requests.

## 1. A template with a uniform expansion rate

Write $M(s)$ for maximum triangle-free order at independence at
most $s$. There are absolute constants $A,\lambda,\epsilon>0$
such that the following holds for all sufficiently large $m$.
Take any index set $I$ of size between $m/2$ and $m$ and any
graph $F$ on $I$ with
$$
                  e(F)\le \epsilon m^3/s^3.                         \tag{1}
$$
One can make a triangle-free graph on more than $2m$ sites with
independence number at most $s$. Give each site $v$ a request
$D_v\subseteq I$ independent in $F$, with disjoint requests on
adjacent sites. Every nonempty independent set $J$ of sites has
$$
           |D(J)|=\left|\bigcup_{v\in J}D_v\right|
                \ge \lambda\max\{s, |J|m/s\}.                       \tag{2}
$$

**Proof.** Put $N=M(s)$ and choose $A$ with $10m\le N\le K m$
using [Ramsey growth](RankLoss.md). In an extremizer $H$ fewer
than $3m$ points have degree below $\eta s$ for a sufficiently
small absolute $\eta>0$, by the uniform independent set argument
in [DisjointBanks §2](DisjointBanks.md). In detail a triangle-free
graph of maximum degree at most $D$ has independence at least
$|V|\log_2 D/(16D)$ for large $D$. Conditioning a uniform
independent set outside each closed neighbourhood gives expected
centre indicator times $D$ plus expected selected neighbours
at least $(\log_2 D)/8$, by splitting at $(\log_2 D)/2$ free
neighbours. Summing gives the bound. Apply it on the low-degree
set with $D=\lceil\eta s\rceil$.

In the full graph repeatedly remove the closed neighbourhood
of any nonempty independent set $J$ with fewer than $|J|m/s$
open neighbours in the current remainder. The chosen sets
together are independent, so at most $s+m$ points are removed.
Keep as potential sites the surviving vertices of **original**
degree at least $\eta s$. More than $5m$ remain. For every
independent $J$ of these sites its neighbourhood in the original
graph has size at least $\max\{\eta s,|J|m/s\}$. Labels will
range over the original graph, including removed vertices.

Give each index an independent uniform label in $V(H)$. The
initial request at a site consists of indices labelled by its
neighbours. Adjacent requests are disjoint by triangle-freeness.
For a fixed $J$ the number requested has binomial mean at least
$\max\{\eta s,|J|m/s\}/(2K)$. With probability $1-o(1)$ every
such union has size at least $2\lambda\max\{s,|J|m/s\}$, taking
$\lambda=\min\{\eta,1\}/(8K)$. Indeed the lower-tail bound for
half the mean is at most $\exp(-|J|m/(16Ks))$, summable against
$N^{|J|}$ because $m/s\gg\log m$.

Every degree in $H$ is at most $s$. The expected sum over sites
of internal request edges of $F$ is at most
$Ne(F)(s/N)^2\le\epsilon m^2/(10s)$. Choose $\epsilon\le\lambda$
so that, simultaneously with the preceding expansion, some
outcome has fewer than $m$ sites with more than $\lambda m/s$
internal edges, by Markov's inequality. Drop these sites. At
each remaining site remove one endpoint per internal edge, losing
at most $\lambda |J|m/s$ from any union. This proves (2).
The choices of removed endpoints can vary from site to site.

## 2. Which entries to keep

Let $G$ be four-clique-free with safe rank $C$, forbidding bare
edges and triangles. Freeze these tests in $G$. Open **any**
independent set $P$ of $m$ pivots. Let $W=V(G)-P$. At $p$
start with the bare neighbour singletons and pairs in $W$ forming
triangles with $p$. An originally safe $S\subseteq W$ has deficit
$d=C-|S|$. It answers a pivot when it contains no complete
current entry there. Write $A(S)$ for the answered pivots.

Put $k=\lfloor\lambda s/16\rfloor$. Work **downwards** through
the cutoffs $g=m,m-1,\ldots,0$. At each cutoff thin the current
lists in any order to inclusion-minimality subject to
$$
                  |A_g(S)|\le k+d\qquad(d\le g).                   \tag{3}
$$
Here $A_g$ uses the resulting lists $\mathcal L_g$. Initially
$|A(S)|\le d$ by returning all answered pivots at once. Feasibility
persists on lowering the cutoff. This is a flat extra allowance
over the actual deficit, in place of the multiplier of
[CriticalPayments](CriticalPayments.md).

Give each entry (with its pivot) its **first depth** $b$, the
least $g$ with the entry in $\mathcal L_g$, or infinity if
discarded already at $m$. Thus each $\mathcal L_g$ consists
exactly of entries of depth at most $g$.

Every entry $B$ of finite depth $b$ at $p$ has a private
certificate $S_B\subseteq W$ of **exact deficit $b$**. It
contains $B$ as the only level-$b$ entry at $p$, and
$|A_b(S_B)|=k+b$. Indeed minimality supplies such a certificate
with deficit at most $b$, since removing the entry increases
the count by at most one. If its deficit were smaller, removing
the entry even after other deletions would leave at least the
old answered pivots plus $p$ answering, contradicting (3) at
$b-1$. The case $b=0$ is immediate.

At the answered pivots of this certificate there are at least
$k/3$ disjoint original forbidden cliques consisting of one pivot
with a blocker in $S_B$ of **strictly greater depth**, possibly
infinite. Indeed a smaller maximal packing would give a cover
of size below $k$ by its union. Dropping the covered exterior
points and inserting all uncovered answered pivots beats $C$.
The same argument with any projection to a single point per
blocker gives matching size at least $k$ by bipartite cover
duality. The private certificates need not coincide. This
strict increase leads to no infinite descent argument, since
entries at infinity have no certificate requirement.

## 3. One fixed collection of obstructions

Maintain rows consisting of the unions of finite-depth entries still
wholly unspent. Initially no exterior point is spent. Use this
procedure **without** physically deleting anything.

1. When two rows share a point, record that point and spend it.
   Retain the names of **all** current owners there. Repeat until
   the rows are disjoint. They stay disjoint.
2. Look in the row union for an original bare edge, a triangle,
   or any edge touching a retained singleton in its row. Each
   such obstruction crosses rows since each row lies in a pivot
   neighbourhood and its bare singletons are isolated there.
   Choose one pair of different owners in it not previously
   charged in this step, whenever possible. Record and spend
   the entire obstruction and charge the pair. Recompute rows
   and repeat while possible.

The physical records are disjoint and cost at most three points
each. A point's recorded owners are those at the time it was
spent. Each incidence comes from a retained entry with the
private certificate of §2. Associated certificates and other
points of those entries are not part of the disjointness claim.
At termination every remaining obstruction contains a pair of
owners already charged in step 2. Let $F$ be the simple graph
of these charged pairs. One may stop earlier if all remaining
obstructions admit a common graph of projections satisfying (1).

## 4. Simultaneous activation or order gain

Use any $I\subseteq P$ with $|I|\ge m/2$ for which $F[I]$
satisfies (1), or use a fresh valid projection graph satisfying
(1) on the final rows of $I$. Take **any** common veto
$Y\subseteq W$ of size at most $m$. These choices may be made
after the thinning and the record packing.

Either we can replace $P\cup Y$ by more than $2m$ sites at cap
$C$, or one originally safe $S\subseteq W-Y$ of deficit $d<s$
has the following properties, with absolute $c>0$.

* One common set of $l\ge\lambda\max\{s,(d+1)m/s\}$ tested
  pivots in $I$ has no complete unspent finite-depth blocker
  in $S$.
* There are at least $c\max\{s,(d+1)m/s\}$ distinct physical
  records touched by pairwise disjoint finite-depth blockers
  in $S$ at distinct tested pivots. The hit point lists the
  corresponding pivot as an owner in that record.
* More precisely let $u_*=\lceil(l-k-d)/5\rceil$. The first
  $u_*$ hits can be ordered with
  their entries at depths
  $$
                     b_i\le d+4(i-1).                              \tag{4}
  $$
  The unions of the assigned blockers with their records are
  pairwise disjoint. The private certificates of §2 have precisely
  those deficits.
  The other owners in a charged obstruction may have larger
  depths.

Thus at maximum order a small terminal projection graph forces
actual use of the set-aside contacts. If no such $I$ exists,
every half-pool already has more than $\epsilon m^3/s^3$
charged pairs in the full procedure, with disjoint physical
records. The activation conclusion always applies if step 2
instead spends **every** obstruction without the distinct-pair
restriction, using the empty terminal graph.

**Proof.** Use the template of §1. Keep $G[W-Y]$ and attach
each site to all surviving points in its requested final rows.
The row unions have no original forbidden clique and preserve
the isolation of retained singletons. Adjacent sites see disjoint
row unions. Hence there is no four-clique, no original bare edge
gains a tip, and site edges are bare. A selected site precludes
each unspent requested singleton by bareness, and each unspent
requested pair by a triangle. A blocker meeting $Y$ is absent
automatically. Points spent in §3 but outside $Y$ remain in the
old graph and may be selected.

If there is an excess, write it as $S$ and an independent set
$J$ of $j>d$ sites. Thus $d<s$, (2) applies, and $D=D(J)$
has the stated miss property. Put $l=|D|$. For large $m$,
$k\le l/16$ and $d<j\le ls/(\lambda m)\le l/16$.

**One packing on this $S$.** For the $i$-th hit, exclude
the $i-1$ used pivots and work inside the surviving part $S'$
of $S$. At most $4(i-1)$ points have been dropped, as shown
below. Put $g=C-|S'|$. For $i\le u_*$,
$$
 g\le d+4(i-1)\le m,\qquad l-(i-1)>k+g ,
$$
since $5(i-1)<l-k-d$. Thus by (3) an unused tested pivot
has a complete level-$g$ blocker in $S'$. Its depth is at most
$g$. Take its first spent point, breaking ties within a step.
There must be one by the miss property. Just before that step
its entire entry was present, so the pivot is indeed an owner.

Delete from $S'$ the chosen blocker and **all selected points
of every record it touches**. Each record contributes at most
two selected points. This holds even for a triangle by original
safety, and records have disjoint supports. There are at most
two blocker points, each costing at most two deletions including
itself. This proves the induction. No later blocker can touch a
previous record or reuse a blocker point. No later assigned
record can meet any previous blocker, as all its selected points
would already have been removed. This proves (4) with simultaneous
physical disjointness. If the records are all common points,
the same calculation uses two deletions per step and gives
$\lceil(l-k-d)/3\rceil$ hits at depths at most $d+2(i-1)$.

The order test also holds for any finite template with the
request conditions and $d\le m$, using the actual $|D|,j,k$
when $|D|>k+d$. In particular a small set hitting
all the possible simultaneous activations can be spent as $Y$.

## 5. How the test applies to a witness bank

In the changing-centre construction of
[DisjointBanks §1](DisjointBanks.md) take the independent pivots
$p_i$ from the disjoint reservations. Use the full lists of §2,
not just the initial opposing-witness contacts. If desired, make
all initial prescribed entries mandatory through every cutoff.
Perform the minimality test only on the others. The proof above
then holds with mandatory entries assigned depth zero, except
that **only optional entries** have the private-certificate
conclusion. The threshold test itself needs no mandatory entries.

**Protecting all the initial tests.** Here is a version where
every hit must use an optional entry, including when the initial
lists are large. Assume the mandatory rows are disjoint and
mutually anticomplete, as in that bank. Modify spending to
remove incidences rather than whole points. A removed incidence
disables every entry there of that owner.

* At a shared point remove every current owner except its
  mandatory owner if there is one. Record the point with the
  removed owners. After this phase each point has at most one
  owner, and each recorded point still in use is mandatory.
* For each remaining obstruction remove **all nonmandatory
  points** of that obstruction from their respective rows.
  Record just these points, retaining the full obstruction as
  evidence. There is at least one such point since the mandatory
  rows alone are legal. A bare pivot neighbour in a mandatory
  row must itself be a mandatory singleton. Repeat until legal.

The recorded supports are still disjoint, and each has at most
two points of $S$. No mandatory entry is ever disabled. The
same installation now tests every mandatory entry on $D$.
Every hit in the proof of (4) uses an optional blocker. Choose
its first removed **incidence** at its pivot to identify the
record. In particular the hit uses a genuine replacement and
has the private certificate even when earlier tests are fixed.
The disjointness here is for recorded supports together with
the selected blockers. Mandatory points omitted from those
supports can recur in the full evidence.

If the procedure spends every conflict, the same fixed record
collection must supply the conclusion after **every** veto of
size at most $m$ and restriction to at least half the indices.
Consequently one can pack $\Omega(m)$ hits disjoint even across
batches. While fewer than $m/6$ hits have been taken, veto the
entire exterior blockers and all recorded supports meeting those
blockers (at most six points per hit), and withdraw the used
pivot indices.
Take another whole batch, which again has the depth profile
(4). This is disjointness across hits in the exterior, and
distinctness of their pivot labels. Other named owners can recur.
Each batch can use a different selection.

## 6. Continuing through certified replacements

The following variant trades the length of the initial packing
for a chain of certified replacements from **each** hit. All
parameters and lists are fixed before installing the sites.

For $h=0,1,\ldots,k$ in increasing order put
$G_h=2s+k-h$. Start with all entries and at step $h$ thin
the preceding lists to minimality subject to
$$
                |A^{h}(S)|\le d+h\qquad (d\le G_h).
$$
Keep the mandatory entries if any. Denote the resulting lists
by $\mathcal B^h$. Feasibility persists since the allowance
increases and the cutoff falls. Every optional entry in
$\mathcal B^h$ has a private certificate of deficit at most
$G_h$ on which equality holds and it is the unique level-$h$
blocker of its pivot. Here level $h$ refers to the allowance,
not first depth.

Starting with $\mathcal B^k$, do the depth procedure of §2
only from $g=2s$ down to zero. Use the resulting finite entries
for the whole spending procedure including the protected version.
The proof through (4) is unchanged for the first
$$
           \min\{u_*,1+\lfloor(2s-d)/4\rfloor\}=\Omega(s)
$$
hits, since it only uses cutoffs through $2s$. Thus at maximum
order the procedure spending every obstruction forces a common
selection with that many optional hits. Every hit has its exact
first-depth certificate and belongs to $\mathcal B^k$.

**Continuation rule.** Fix any optional entry in $\mathcal B^h$
and its allowance certificate $T$ of deficit $a$. For every
$1\le j\le h$, on that same $T$ one can find at least
$\lceil j/3\rceil$ disjoint pivot-blocker cliques at answered
pivots with entries in
$$
                   \mathcal B^{h-j}-\mathcal B^h.                   \tag{5}
$$
Indeed take a maximal such packing of size $u$ among the
$a+h$ answered pivots. If $3u<j$, remove the at most $2u$
exterior points used. The deficit is now at most
$a+2u\le G_h+j=G_{h-j}$. At least $a+h-u$ pivots answer at
the earlier step, by maximality of the packing. This exceeds
$a+2u+h-j$, impossible. No entry in the difference can be
mandatory. The same proof works on the first-depth certificate
of a hit of depth $b$ if one uses the difference
$\mathcal B^{k-j}-\mathcal L_b$ instead. For that version a
replacement could still be in $\mathcal B^k$, so use the
allowance certificates for the strict chain below.

Choosing $j=1$ recursively from a hit gives **$k+1$ distinct
optional entries**, all with certificates of deficit at most
$2s+k$. At each move the previous certificate contains the next
blocker and its next pivot answers at the current level. The two
pivots differ because the current pivot does not answer. The
entries are distinct by nesting. Larger jumps give the disjoint
alternatives (5) at the same node, with no requirement that their
later branches be disjoint. At level zero the answer allowance is
the actual deficit and the argument stops. This identifies the
finite endpoint of this replacement process. It does not rule
out a chain supported on repeated physical points, nor assert
that the first-depth and allowance certificates are identical.

**Physical separation along a shorter chain.** Start at any
one hit. With $i$ previously chosen cliques, let $Z$ contain
their union and any $z$ further forbidden vertices. Take
$j=3i+z+1\le h$. Remove $T\cap Z$ and ignore the answered
pivots in $Z$. The new deficit is still at most $G_{h-j}$.
If all remaining answered pivots still answer at level $h-j$,
the earlier inequality gives
$a+h-|Z\cap P|\le a+|T\cap Z|+h-j$, contrary to $j>|Z|$.
Thus a next clique avoids $Z$. So $r$ further moves with all cliques
pairwise vertex-disjoint can be made whenever
$$
                 3r(r+1)/2+(z+1)r\le k .                          \tag{6}
$$
The extra forbidden set may change after each move. In
particular for fixed $z$ the length is $\Omega(\sqrt{s})$.
This separates the actual cliques, not the full certificates.

At maximum order the total number of physically disjoint cliques
in such chains can reach $\Omega(m)$ by **restarting** the
construction. Keep the same $m$-point opening,
thin just on the unspent index set $I$ using selections in
$W-Y$, and run §1 on $I$. Here $Y$
consists only of the spent exterior points. All proofs apply
since these selections are closed under taking subsets, and
the original full-list inequality still holds. Restrict mandatory
lists to the surviving entries. Until $m/2$ cliques are spent
there are at least $m/2$ available pivots and $|Y|\le m$.
Take one whole chain of the length in (6) with $z=0$ per round.
Only this restarted conclusion changes the lists between rounds.

The test separates contact counts from actual use. Even a huge
packing cannot explain failure if a veto of size at most $m$
prevents all common activations with (4). The remaining issue
is whether the activated records can keep supplying fresh
blockers at the private certificates without an affordable
change of rows. Nothing here rules that out at Ramsey order.
[Finite checks](activation_depth.py) exercise the two orders of
thinning and packing, the matching of records to used points,
and the independent-set expansion step. This is a paper proof.
