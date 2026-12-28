# Paying a batch of alternating boundaries

**Result.** Two disjoint boundaries can pay two deletions even when
*every* contact in the local $Y,V$ rows disappears on exposing
both boundaries. The same cross edges arranged on a cycle pay
$d=k+1$ deletions at cap $C$ under the rank and matching conditions
below.

For every $d\ge2$ we give connected noncolourable K₄-free hosts
where every paid walk has that debt. In every good terminal signing
all four orientations at every designated root have outside
bipartite transversals and **no independent outside transversal**.
Both signs admit the batch with the original anchors. On these hosts
one can also prescribe lists of permitted rows so that the **minimum**
independence number, allowing arbitrary triangle-free cross edges
between the prescribed blocks, is
$$
                         C+d-\nu ,
$$
where $\nu$ is the maximum matching size from blocks to their lists.
Every listed choice succeeds individually. With one common choice
the excess $d-1$ is unavoidable, already one for two blocks.
The unrestricted family has a full matching.

Base and reference are both
`abf2f98c4966e44b27619648dad3607abbbc4330`. Refreshing
`research/ramsey-relative-recurrence` through GitHub gave an identical
comparison, zero commits and zero changed files. Work is confined to
`RamseyRelative/Parallel/08-batch/` on `research/rr-08-batch`.

## 1. What survives exposure

Let $G$ be K₄-free of safe cap $C\ge4$. A marked edge lies in an
ambient triangle and all other edges are bare. Keep this classification
after deletions. A safe set contains neither a bare edge nor a triangle.
Take one good signing on the terminal set $F$ of order $N$ and
choose **one whole side** $H$.
It contains all bare edges and one colour of marked edges. It is
triangle-free and every independent set in it is ambient-safe,
since every host triangle in $F$ has both colours. No independence
test is transferred to the opposite side.

First take two disjoint boundaries $B_1,B_2$, then more generally
$r\ge2$. Each consists of a root $o_i$, its one bare neighbour
$p_i$ and its four marked neighbours inducing an alternating link
four-cycle, with no other root contacts in $F$. Put
$$
 P=F\setminus\bigcup_i B_i,\qquad J=H[P],\qquad c=C-r.
$$
Any independent set in $J$ can take all roots, so $\alpha(J)\le c$.
For one boundary use $P_i=F-B_i$, $J_i=H[P_i]$ instead.
As in [Split](../../Alternating/Split.md), both original rows on
either shore individually hit all independent $(C-1)$-sets of $J_i$
and jointly hit the $(C-2)$-sets. Indeed an avoiding set could gain
the root and the missed shore vertices safely. The spokes are marked,
the shore is independent in the host, and a triangle at a missed
shore vertex with two exterior points would be monochromatic.

Use the seven sites in [Seven §1](../../Private/Seven.md) in each
block, with edges
$$
 xy,\ yz,\ xv,\ zv,\ yt,\ uv,\ vw,\ wt,\ tu .
$$
The rows in site order $x,y,z,u,v,w,t$ are $X,Y,X',U,V,W,T$.
In a one-block comparison at cap $C$, the row at any site together
with its site neighbours is independent by triangle-freeness.
In particular for $b=C-1$ and $m=b-2$, $|Y|\le C-3=m$ and
$|V|\le C-4=m-1$. The independent pair $y,v$ forces $Y\cup V$
to hit every top of $J_i$. It misses $X\cup X'$ and has size at most
$2m-1$, even with changed anchors.

A local row $\rho_{is}\subseteq P_i$ at site $s$ becomes $\rho_{is}\cap P$.
**Drop every contact to the other boundaries.** Use the same notation
for the projected rows. New rows directly on $P$ are allowed. Require
each row independent in $J$ and disjoint rows on every site edge,
including cross edges. Also require the site graph $Q$ itself
triangle-free. These are exactly the triangle tests by the number of
sites in a triangle.

For independent site subsets $S_i$ with no cross edge between them,
the available exterior is $P-\bigcup_i\bigcup_{s\in S_i} \rho_{is}$.
Its rank plus $\sum_i |S_i|$ must be at most $C$. This is precisely
[Joint §1](../../Traces/Joint.md) with arbitrary exterior contacts.
The next step removes all tests on unions of rows from different
blocks. If trying both signs, compare the two whole results at the end.

## 2. Coupling the two blocks

For two blocks add
$$
 y_1v_2,\ y_1t_2,\ v_1y_2,\ v_1u_2
$$
and the reversed prescription with $1,2$ exchanged, counting
duplicate edges only once. In general choose a permutation $\pi$
without fixed points, for example a single cycle. For every
$j=\pi(i)$ add
$$
                y_iv_j,\quad y_it_j,\quad v_iy_j,\quad v_iu_j .       \tag{1}
$$
One can always empty every projected $Y,V$ row, keeping the other
five fixed. Alternatively retain them if the disjointness checks pass.
By using empty rows in the recurrence below, one avoids a pairwise
compatibility test between options at different blocks.

**Triangles.** Cross edges alone are bipartite with parts of types
$\{y,u\}$ and $\{v,t\}$. In any other block the cross neighbours
of a $y$ are contained in $\{v,t\}$, those of a $v$ in $\{y,u\}$,
those of a $t$ in $\{y\}$ and those of a $u$ in $\{v\}$. Each list
is independent there. This covers two-cycles as well.

Fix any independent $I$ in $J$. A site is available if $I$ misses
its projected row. In block $i$ let
$$
\begin{aligned}
 a_i &= \#\{\text{available sites among }x,z\},\\
 h_i &= \max\{a_i,\ \mathbf1[\text{some }u,w,t\text{ available}]\},\\
 s_i &= \mathbf1[\text{some }u,w\text{ available}].
\end{aligned}
$$
For any independent choice of available sites,
$$
                  \sum_i |S_i|\le r+\sum_i(h_i+s_i).                \tag{2}
$$

Ordinarily allow block $i$ one site plus $h_i+s_i$.
If an anchor is taken it excludes $y,v$, and at most $1+s_i$
further sites fit among $u,w,t$. Without anchors, taking at most
one of $y,v$ leaves at most $h_i+s_i$ among $u,w,t$, since two
require both $u,w$. The sole possible excess comes from taking
**both** $y_i,v_i$, in which case nothing else fits there. But
(1) then leaves only $x_j,z_j,w_j$ at its successor, contributing
at most $h_j+s_j$. Such successors are distinct and cannot themselves
be doubled. This proves (2). It uses no bipartite hypothesis and
no single-block top test.

## 3. A sufficient recurrence with local rank tests

For each block offer a nonempty list of labels $\ell$ for its row
options. Require the following certificates on the same chosen $J$.

* Cover all independent $I\subseteq P$ with $|I|>c-3r$ by regions
  $M\subseteq P$, meaning each such $I$ lies in some $M$. One
  region $P$ is allowed. Below the threshold, including equality,
  $\alpha(Q_i)=4$ gives $|I|+4r\le C$ immediately. Indeed the
  four-set $xzuw$ works and the disjoint edges $xy,zv,wt$ preclude five.
* In each region partition its vertices into private parts $D_i$,
  parts $E_\ell$ indexed by labels, and a remainder $D_0$.
  Give all these parts upper bounds on their induced independence
  numbers summing to at most $c$. The partition and bounds may
  depend on the region. Ignore edges across parts in these counts.
* For an option $\ell$ of block $i$, write $p,q$ for the bounds
  on $D_i,E_\ell$ in that region. With its projected rows require
  the following deletions to give the indicated upper bounds in
  **every** region. Delete just the portion lying in the part.

| Part | Delete | Rank at most |
|---|---|---|
| $D_i$ | each of $X,X',U,W,T$ separately | $p-1$ |
| $D_i$ | $X\cup X'$ | $p-2$ |
| $E_\ell$ | each of $U,W$ separately | $q-1$ |

Thus there are at most eight removal tests per option per region.
For rows fixed in advance a singleton list per block suffices. The same
option must be used across all regions.

Choose $\ell_i$ once for each $i$ and let $\lambda$ be the number of
distinct labels used. For a trace in the region the deficit
$p-|I\cap D_i|$ pays $h_i$. In particular the two anchor losses
are simultaneous, but missing $U$ need not cost a third unit there.
Whenever $s_i=1$, the deficit on $E_{\ell_i}$ is at least one.
Count each such label just once. Repetitions cost at most $r-\lambda$, so
$$
            \sum_i(h_i+s_i)\le c-|I|+r-\lambda .
$$
Together with (2) this proves the independence bound $C+r-\lambda$.
The order is $|P|+7r=N+r$ and $J$ is preserved induced.

An explicit recurrence starts with $f_0(\varnothing)=0$ and infinite
cost for unreachable states. From state $L'$ of used labels at step
$i-1$, for each allowed $\ell$ of block $i$ update
$$
 f_i(L'\cup\{\ell\})\ \gets\
 \min\bigl(f_i(L'\cup\{\ell\}),\, f_{i-1}(L')+\mathbf1[\ell\in L']\bigr).
$$
The minimum final cost equals $r-\nu$. Representatives for distinct
used labels give a matching, and a maximum matching extends to choices
for all remaining blocks using their nonempty lists. Thus ordinary
maximum matching replaces this subset recurrence.

A full matching with $r=d$ pays exactly $N+d$ at cap $C$. If
$r>d$ restrict away the surplus new sites. For $r<d$ a successful
batch leaves debt $d-r$ and the actual constructed triangle-free
graph. A further extension has to use that graph's own ranks.

[Joint §2](../../Traces/Joint.md) also has a multiplicity test
with all allowed old traces as constraints. Here (1) pays for
disappearing contacts, and the local rank losses reduce the
choice problem to matching. Neither recombination of copied
restrictions in [Live](../../Traces/Live.md) nor the ordered splice
in [Switch](../../Traces/Switch.md) is needed. The lists below
restrict replacement rows, distinct from the guard-preserving
chord budgets in [Hitting](../../Traces/Hitting.md).

## 4. A host with a common exterior and genuine paid walks

Fix $d\ge2$, set $r=d$, and provide $L\ge d$ labels. Construct
a single host before imposing any lists. We use the 40-point core
from [Bipartite/Example, sections 1–2](../../Bipartite/Example.md) and the
live construction from [Bipartite/Live §1](../../Bipartite/Live.md).
The $d$ roots share two classes of neutral vertices and many
anchor contacts. They also use each other's boundaries as
their outside transversals.

### Boundaries and cores

Take disjoint boundaries with leaf $p_i$ at $o_i$ and link shores
$R_{i0},R_{i1}$ and $B_{i0},B_{i1}$. Here $B_{ij}$ denotes an
individual link vertex, while $B_i$ denotes the six-vertex boundary.
Give the spokes to $R,B$ colours $0,1$ respectively and the edge
$R_{ia}B_{ib}$ colour $1\oplus a\oplus b$. There are no edges
between boundaries. No further vertex will see $o_i$ or $p_i$.

For each shore name $A=R,B$ and block $i$ make a core $K_{Ai}$.
Write $a_j=A_{ij}$ and let $c_j$ be its opposite-shore counterpart.
The following rules specify the core and its contacts.

* Put in $h_{sbj}$ for $s,b=0,1$ and $0\le j<4$. Join each to
  $a_b$ in colour $s$. For $j<2$ join it to $c_j$ in colour
  $b\oplus j$, and join $h_{s0j}$ to $h_{s1j}$ in colour $1-s$.
* Match $h_{0bj}$ to $h_{1,1-b,\bar j}$ by a bare edge, where
  $\bar j=1-j$ for $j<2$ and $\bar j=j$ otherwise.
* For each $b,j,k$ with $\max(j,k)\ge2$ add a guard $g_{bjk}$,
  bare to $a_{1-b}$. Join $h_{0bj}$ to $h_{1bk}$ in colour 0,
  and the guard to these two points in colours 1 and 0 respectively.
* **Copy just the $a$ contacts** of this core to every other
  $A$ shore, preserving index and colour or bareness. Keep its
  $c$ contacts confined to block $i$.

A triangle meeting a core and containing a copied anchor from a
different block cannot use a $c$ of this core. The two core points
and copied anchor in any such triangle therefore replicate an
original triangle. Inside the neighbourhood of the core the copies
of $a$ have no additional adjacencies that can complete a K₄.
The copied marked contacts really are marked, since every $h_{sbj}$
has a neighbour of the other first index with the same $b$ via
a guard pair. Thus the original marking, K₄ and signing checks
of Example §1 persist. Each core point sees at most one member of
each shore of each block.

We recall the two core facts used in the counts.

1. A safe selection takes at most 32 core points. At loss
   $\delta=32-|I\cap K_{Ai}|$ it can include at most $\delta$
   of $c_0,c_1$. The eight matched pairs and 24 guards give 32.
   At loss zero or one, the selected $h$ points all have the
   same first index. Label each matched slot by $(b,j)$ of its
   $h_{0bj}$ endpoint, and its two states by the first index of
   the selected endpoint. Choosing state 0 forces state 0 at
   every occupied $(1-b,\bar k)$ with $\max(j,k)\ge2$ and the corresponding
   guard present. The four slots with $j\ge2$ form a bidirected
   four-cycle, and each other slot has both possible opposite-index
   attachments into that cycle in both directions. Deleting one
   slot or one directed arc leaves strong connectivity. Thus at
   loss zero both columns $j<2$ give triangles prohibiting $c_j$,
   and at loss one at least one column still does. Larger losses
   are automatic.
2. In sign $\sigma$, all guards and the eight $h_{\sigma bj}$
   give an independent 32-set contained in the union of the two
   $A$ rows at **each** block. Its contacts in sign $\sigma$
   to the two $c_j$ are exactly the two points with $j<2$ and
   $b\oplus j=\sigma$.

### Auxiliary vertices and live debt

For every pair of $R$ vertices from different blocks add a point
adjacent to those two vertices only at this stage. Call their set
$Z_*$, with no internal edges. Both contacts are bare. They will
rule out proposed cross edges in the sharpness argument.

To obtain the assertion for **every** terminal signing take a fresh
reference edge. Use the [distant senders](../../DegreeThree/Forced.md)
as in Bipartite/Live §1 to force the indicated relative colours on
all prescribed marked edges except root spokes. Each attachment
has its own interior and forces equality or inequality to the
reference. The two signal edges have endpoint distance at least
four inside the sender. Hence no triangle with a private vertex
straddles senders or uses an unintended old edge, and no new vertex
sees both members of any one shore. The senders are K₄-free, and
the prescribed colours extend by their two allowed assignments.
With alternating rim colours, specifying any one spoke propagates
the opposite colour along the incident rim edge of that spoke's
colour and then around the cycle. Thus either assignment of
constant opposite spoke colours to the shores is allowed.

Also take $d$ disjoint copies of a vertex-minimal K₄-free
edge-Ramsey graph for two triangles, discarding edges in no
triangle. Such seeds exist by the seed theorem used in
[Bipartite/Live](../../Bipartite/Live.md).
Let $D_*$ comprise $Z_*$, the reference endpoints, sender
interiors and all seed copies, and set $s=|D_*|$.
All subsequent edges are bare.

### Two neutral classes

For each $A=R,B$ create an independent class $N_A$ as follows.

* Provide one private neutral for each point of the opposite
  $d$ cores and each point of $D_*$. Join it to its assigned point.
* Add $2d+L$ indexed neutrals, with the same indices on the two
  sides. Reserve one index $(i,b)$ for each block and bit, and
  use the other $L$ indices as labels. Write $M_\ell$ for the
  pair of neutral vertices with label $\ell$.
* Join **every** neutral of $N_A$ to one $A$ vertex in **each**
  block. At index $(i,b)$ choose $A_{ib}$ in block $i$. For a
  private neutral use an index missed by its assigned point in
  each block, possible by the one-per-shore property. Resolve
  all free choices by the smaller available bit.
* Join $N_R$ to $N_B$ completely except for matching indices
  and the two private neutrals assigned to the same point of
  $D_*$.

Every neutral neighbourhood is independent in the host. Its link
neighbours lie on a single shore in each block. Its target misses
them and is adjacent to no opposite neutral joined to this neutral.
Opposite neutral neighbours use only opposite-shore links and lie
in one independent class. This proves the bare assertion, hence
also K₄-freeness and preservation of all earlier triangle tests.
The host is connected since the neutral classes induce a complete
bipartite graph minus a partial matching and every other part
reaches them.

All triangles lie in the colourable part or in a single seed.
The good prescription extends on the colourable part. Consequently
each minimal noncolourable marked witness lies in one intact seed
and uses all its vertices. Any deletion there makes it colourable.
Thus every live walk to colourability, in particular every paid
route supplied by [the adaptive walk theorem](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean),
takes one vertex from each seed, with $k=d-1$. For existence use
$q=20$, $\beta=16$ from [intrinsic20](../../../Cap19Research/AdaptiveClosure/lean/Intrinsic20.lean)
and the cap proved below, which exceeds eight. This uses no choice
of ties and no counting of failed trials. The senders survive.
Up to common colour interchange every good terminal signing agrees
on the forced part, even when colours of surviving marked edges
in the seeds are arbitrary subject to goodness.

### Cap and local transversals

Write
$$
 H_* = |N_A|=40d+s+2d+L,\qquad c=H_*+32d,\qquad C=c+d.
$$
The host order is $6d+80d+s+2H_*$ and $N$ is this order minus $d$.
In counting safe sets include deleted vertices for the ambient
bound. Call the part off all boundaries the exterior part.

If both neutral classes occur, at most two neutral points occur by
the omitted matching. Here and when neither occurs the exterior
count is at most $64d+s+2\le c-4d$. At most $5d$ boundary points
fit by the bare root pairs. Otherwise let $N_A$ be the sole
represented class. Each selected opposite-core point and each
selected point in $D_*$ costs its own distinct missing private
neutral. If $f$ indexed neutrals are absent from $N_A$, and
$\delta_i$ is the loss from 32 in $K_{Ai}$, the exterior count is
at most
$$
                         c-f-\sum_i\delta_i.                      \tag{3}
$$
Each chosen $A$ link vertex costs its reserved indexed point.
The number of chosen opposite links is at most $\sum_i\delta_i$
by the core bound. At most one of each $o_i,p_i$ fits. This proves $C$.

On either actual terminal sign take all of $N_A$, the independent
32-set of each $K_{Ai}$ for that sign and one of each $o_i,p_i$.
This attains $C$ independently, proving exactness of both sides
and the ambient cap. In $J_i$ omit the $i$th boundary choice to
get a top of size $C-1$. All its points except the other $d-1$
root-pair choices lie in the original $A$ row union at block $i$.
An independent outside set misses at least one endpoint of each
of those bare pairs. Choose the missed endpoints simultaneously
to give a top avoiding that set.

Conversely **any one** other bare pair $\{o_j,p_j\}$ is outside
the two anchor rows and hits every top of $J_i$. Otherwise one
could add the leaf $p_j$. This gives the four bipartite hypotheses
and the absence of independent outside transversals at once,
for every block on both signs. The local obstruction to independent
transversals uses precisely the contacts that disappear in the batch.

## 5. The repairs and their exact joint cost

Choose either sign $H$ once. Keep $R_{i0},R_{i1}$ as the anchors
at $x_i,z_i$ with their original rows. There are no interboundary
anchor contacts. Choose two different guards $g_i^0,g_i^1$ in
$K_{Ri}$. Put
$$
      L_i^b=N_H(R_{ib})\cap K_{Bi}\quad (b=0,1).
$$
These two independent sets are disjoint by the construction of
the $c$ contacts. For option $\ell$ at block $i$ use
$$
\begin{aligned}
 Y_i&=\{o_{\pi(i)}\},& V_i&=\{p_{\pi(i)}\},\\
 U_i=W_i&=M_\ell\cup Z_*\cup\{g_i^0\}\cup L_i^0,&
 T_i&=\{g_i^1\}\cup L_i^1 .
\end{aligned}                                                     \tag{4}
$$
For the individual repair these are rows in $P_i$. All rows are
independent. In particular the two indexed neutrals of $M_\ell$
are nonadjacent, and neither sees any core or $Z_*$. The latter
points have no core contacts. The guards in (4) are from the
other core class than $L_i^b$. The rows at $u,w$ miss the row
at $t$. All other disjointness requirements follow from the
two root-pair rows and the absence of interboundary edges.
After joint projection $Y_i=V_i=\varnothing$ and the other five
rows are unchanged.

### Certifying the private and shared losses

The two regions in §3 are $P-N_B$ and $P-N_R$. The omitted case
of both classes represented has size at most $c-4d$ by §4.
In the region keeping $N_A$ use these parts.

* $D_i$ consists of $K_{Ai}$ and the two reserved neutrals
  of $N_A$ indexed by $(i,0),(i,1)$. Its bound is 34.
* $E_\ell$ is the one member of $M_\ell$ on this side, of bound 1.
* The remainder has bound $40d+s$ by the private neutral matching,
  counting the neutral even when its target was deleted.

These bounds add to $c$. For $A=R$, each missed anchor row costs
its own reserved vertex. For $A=B$, adjoin the missed $R$ anchors
of block $i$ to the selected **original** core points. This is
independent in $H$, hence safe, so the number adjoined is at most
$\delta_i$. For $U,W,T$, missing their indicated guard costs
one core point in $K_{Ri}$ at $A=R$. At $A=B$, missing the
indicated $L_i^b$ allows $R_{ib}$ to be adjoined to the original
core selection, again costing one. Finally both $U,W$ contain
$E_\ell$. This verifies all eight tests, without charging an
anchor and a guard loss separately when they may coincide.

### Partial batches, including individual repairs

In fact any subset $A'$ of the $d$ blocks can be repaired in one
step. Put $a=|A'|$ and let $\lambda$ be the number of distinct labels
used on $A'$. Keep the old graph on $P$ and all unrepaired
boundaries induced. For each repaired block $i$ use (4).

* When $j=\pi(i)$ is unrepaired, retain both contacts $y_io_j,v_ip_j$.
* When $j$ is repaired, drop both contacts and use (1).

There are no other changes to rows or contacts. The two-block
triangle check still applies. An old boundary touched by a new
block has just the two indicated edges from its unique predecessor,
with different endpoints on each side. Neither $y_i$ nor $v_i$
has a contact in $P$. Thus no triangle mixes old and new blocks.

Let $I$ be the portion of an independent set on $P$. If both or
neither neutral classes occur, the bound $c-4d$ leaves room for
at most five chosen vertices per boundary, old or new. Otherwise
use the region with the represented class. At each unrepaired
block $j$ the selected links cost at most the deficit on $D_j$,
by the reserved points and the opposite-core bound applied to
the original vertices. There is one additional allowance for
$o_j,p_j$ together.

At each repaired block $i$ use the proof of (2) with availability
measured on $P$. A double $y_i,v_i$ saves the successor allowance
by (1) at a repaired successor. At an unrepaired successor it
forbids both $o_j,p_j$ and saves the same unit. The permutation
keeps the savings distinct. The private and label counts in §3
now give the bound $C+a-\lambda$.

In particular every option alone has cap $C$. This proves the
single-block inequality for **every** independent site subset,
since for any fixed subset the whole remaining choice is exactly
an independent set of $J_i$ off its rows.

### Exact optimum with the prescribed rows

For the full batch, just juxtaposing projected blocks fails even
for distinct labels. A common exterior maximum of size $c$ can
take **all** $2d$ sites $y_i,v_i$ if there are no cross edges.
Its size becomes $C+d$. Rule (1) repairs this loss.

For the converse, allow **any** triangle-free cross edges between
repaired blocks, keeping the internal site graphs and the rows
to $P$ and unrepaired boundaries fixed. All $4a$ sites of types
$x,z,u,w$ must be independent together. For two anchors from
different blocks their point in $Z_*$ forbids the cross edge by
a triangle. Each anchor contains such a point in its row, and
every $U,W$ contains all of $Z_*$, which is nonempty. This forbids
the other cross pairs as well.

Take all $N_B$ except the $\lambda$ neutrals at used labels. In each
$K_{Bi}$ take the sign's 32-set, removing its two $R$ contacts
exactly when $i$ is repaired. The result misses all four rows per
repaired block and avoids every $Z_*$ point. Add all $4a$ sites
above and the $d-a$ unrepaired roots. This is independent of size
$$
                 H_*-\lambda+32d-2a+4a+(d-a)=C+a-\lambda .
$$
Thus the mixed construction is optimal for every fixed option
vector. Minimising over the lists gives $C+a-\nu(A')$, with
$\nu(A')$ the matching number on the selected blocks. Two
boundaries with the same unique label force $C+1$ even allowing
all cross edges, and two distinct labels give exactly $C$.

With restricted lists a maximum matching pays $\nu$ deletions at
cap $C$, leaving $d-\nu$ and the remaining old boundaries. With
the full lists and $L\ge d$ this gives $N+d$ at cap $C$ and no
remaining debt. A matched prefix can be enlarged by replacing
another old block and updating the affected predecessor contacts.
The proof for each prefix refers back to the original $H$ and the
common $P$, so this operation never requires safety after rewiring.

## 6. Scope

The matching obstruction is exact for the prescribed menus on this
family. Restricting the menus is unnecessary for the positive result.
There are even other extensions of these hosts. For instance, restore
each deleted seed vertex with just its two private neutral neighbours.
They are nonadjacent and the same neutral count (3) charges every
selected seed point without any internal seed restriction. This
alternative is analogous to [Components/Live](../../Components/Live.md).

The result concerns simultaneous seven-site solutions on a common
induced exterior. The rank cover and disjoint private budgets have
not been deduced from the four bipartite hypotheses alone.
The construction needs disjoint boundaries that a general paid
walk may lack. The uniform comparison remains open.
No independent set of a rewired graph was assumed safe and no
replacement block is used as a new signed host.

## 7. Finite checks

The arguments above are proofs. [check.py](check.py) supplies
separate finite controls. Run from the repository root with Python
3.10 or newer and assertions enabled. The command and actual output
here used Python 3.12.16.

~~~sh
python3 -B RamseyRelative/Parallel/08-batch/check.py
~~~

~~~text
d=2 local=27 independent tuples=612 tight=82
d=2 skeleton=356 tops=16 deletion tests=128 lower witnesses=18
d=3 local=27 independent tuples=14744 tight=646
d=3 skeleton=552 tops=48 deletion tests=288 lower witnesses=128
~~~

* The site check uses a cycle of length two or three. It takes
  all independent site tuples respecting (1), checks triangles
  and verifies (2) at the smallest possible availability sets,
  namely the chosen sites themselves. Both counters are monotone.
  The tight count records equality with those counters.
* The model check uses $L=d$, both signs and both shores, with
  blocks numbered from zero. It builds the specified graphs
  **without senders or Ramsey seeds**, keeping $Z_*$ and its
  private neighbours. It checks marking, K₄-freeness, triangle
  splitting, the displayed top witnesses, row legality and lost
  contacts. It checks all eight removal inequalities per region
  and option by exact recursion on parts of at most 42 vertices,
  branching on omission of a vertex or inclusion and removal of
  its closed neighbourhood.
* For every vector of labels or unrepaired blocks on both signs
  it constructs the mixed graph, checks order and triangle-freeness,
  tests the common neighbours forbidding cross edges and verifies
  the explicit independent set of size $C+a-\lambda$. The tests
  do not enumerate large-host safe sets or simulate a paid walk.
  Liveness, forcing under arbitrary signings and the unbounded
  family use the paper proof. No solver or Lean replay is assumed.
