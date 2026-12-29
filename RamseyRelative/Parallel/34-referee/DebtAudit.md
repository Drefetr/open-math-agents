# Debt · Exact loss when restored vertices use sets of labels

The claims of [Debt](../24-synthesis/Debt.md) stand with the fixed signing,
projection and walk rules there. The following argument also allows each
designated vertex to see **several free pairs**. Each such neighbourhood is
fixed before testing independent sets. This gives an example where every
singleton prescription fails and a row containing both free pairs succeeds.

The inputs are [19](https://github.com/Drefetr/open-math-agents/blob/2564b22e1ba4a211bc38826645fd543697115336/RamseyRelative/Parallel/19-spoke/README.md),
[20](https://github.com/Drefetr/open-math-agents/blob/ae5f8dd92a9f1c3cc93ef5b5362f16b1543e4ffb/RamseyRelative/Parallel/20-batch/README.md)
and [20 Examples](https://github.com/Drefetr/open-math-agents/blob/ae5f8dd92a9f1c3cc93ef5b5362f16b1543e4ffb/RamseyRelative/Parallel/20-batch/Examples.md).
All conclusions below are paper arguments.

## Ledger

| Claim in Debt | Inputs and hypotheses | Verdict and scope |
|---|---|---|
| §1, lines 7–9 | 19 §§6–7, old labels identified, boundaries discarded | Correct for the specified old edits. The guard threshold and selective witnesses belong to different hosts. |
| §1, lines 11–19 | 20 §1, fixed batch already triangle-free with independence at most $C$, fixed $W$, every old edit incident to $W$ | Exact for one extra vertex and the stated edits, including the empty site demand. |
| §1, lines 21–30 | 19 §§1–2, one surviving edge in the projected $W$, centres from the original opposite side | Exact test for those leg insertions. A residual with sites has no automatic centre. |
| §2, lines 34–51 | 20 Examples §§1–2,4, either side of the displayed signing, distinct reserved labels | The old side extends induced by $t$. The missing-label count is made **before** adding the selected vertices. |
| §2, lines 53–66 | 20 §3 and Examples (9), fixed projected rows and internal graphs | Equality in (1) after minimising over all legal crosses. The upper construction even permits independent choices of the two internal graphs by block and any derangement after projection. |
| §3, lines 70–78 | 19 §4 before selection, 20 Examples §§1–2, private targets retained as vertices | Correct ambient cap and four local minima of two per block. These tests precede common exposure. |
| §3, line 80 | Edge-minimal marked witnesses, adaptive recursion and its two scores | Exactly $r+t$ paid steps for all adaptive tie choices. The designated vertices go first. |
| §3, lines 82–86 | Same terminal signing, bare spokes or specified marked spokes and erasures | Both variants give (1). Only the former keeps $J$. Retaining the old boundaries and restoring every bare neighbourhood keeps all of $H$ and pays the full debt. |

## 1. One more vertex

Compare old pairs on the same labels. Preserving $J=H[P]$ means no net edit
inside $P$. Each edit at the boundary link $\ell$ in 19 §6 passes this test,
and the extra-neighbour choice there preserves $H$. The $k$ guards on a
protected nonedge give $k$ edge-disjoint two-step paths **for that pair**.
With original spokes, the lifted selector for a missed core triangle forces
some such nonhost addition, hence at least $k$ old bare losses. The
$\ell$ edit attains $k+1$ changes for either side of every signing after
the specified deletion. Retaining a one-failure assignment forces another
erasure inside $P$. In 19 §7, below $5(\lambda+2)$ changes, the selective
$xyz_e$ witness forces a leg at each erased clause, hence $\lambda$ separate
path losses besides erasure and addition. A missed opposite clause instead
forces $xy$ and $\lambda+1$ losses via the centre and its copies. The
$\lambda+2$ minimum uses that family's specified signing. These prices
do not transfer to a batch by identifying names.

For a fixed triangle-free batch $K$ of independence at most $C$
on $P$ and sites $Q$ with rows $R_s$, let $D,L$
be exterior erasures and insertions all incident to the prescribed new
neighbourhood $W\subseteq P$. Require $K-D+L$ triangle-free and $W$
independent there. Avoiding the new vertex, a violation exists precisely
when some independent $(C+1)$-set of $K-D$ contains no pair of $L$.
Taking the vertex excludes $W$, so all edits disappear. For each
independent site set $S$ the maximum residual size is
$$
 |S|+\alpha\big(J[P\setminus(W\cup\bigcup_{s\in S}R_s)]\big)\le C.
$$
Thus one independent site neighbourhood, using only rows disjoint from
$W$, must hit every $S$ attaining equality. This is sufficient and necessary,
even for $S=\varnothing$. The independence and disjointness conditions
enumerate the triangles through the new vertex.

For a projected original spoke assignment $W$ as in 19 §1 with
only $uv$ in $J[W]$, erase it. Opposite centres in $P$ are outside
the restored link and pairwise nonadjacent by K₄ exclusion at $uv$.
Retain a centre if one leg has neither a common neighbour in $J-uv$
nor a site row containing its ends. One passing leg per retained centre
is jointly legal. Two such additions at a shared endpoint would need an
edge between centres to make a triangle. Denote the retained centres by
$Z$. An old violation must use $u,v$ and $C-1$ further independent
vertices outside $N_K[u]\cup N_K[v]\cup Z$, and conversely. This gives
the stated $C-2$ bound on that residual, **including sites**. If the
edge vanishes in projection and there are no edits the first test is
automatic. Changing sign requires a fresh batch test.

## 2. Host and paid steps

Use $r\ge2$ blocks and $1\le t\le r$ designated copies among $r+t$
seeds. Write $[r]=\{0,\ldots,r-1\}$, $M(B)=\bigcup_{\ell\in B}M_\ell$.
For designated index $j$ prescribe a nonempty $B_j\subseteq[r]$.
Debt takes $B_j=\{j\}$ on $D_0\subseteq[r]$. Write $B(X)=\bigcup_{j\in X}B_j$.
Assume $|B(X)|\ge|X|$ for every set of designated indices $X$.

Take the fixed $D_*$ of 19 §4, of order $q_*$, before the selector.
The two pentagons force opposite values at their common spoke. Removing
any clause frees the damaged pentagon to be coloured along a path with
the common spoke fixed by the other pentagon. The input from
[Forced §1](../../DegreeThree/Forced.md) consists of separated senders
forcing the edge signs up to inversion, extendible off $a$. Private
sender interiors meet the earlier graph only at the signal edges and
introduce no mixed triangles. In particular $D_*$ is K₄-free,
noncolourable, with every edge marked, $D_*-a$ colourable and precisely
nine marked spokes at $a$.

Use exactly the cores, boundary links, markers, private, reserved and
free neutral labels of 20 Examples §1. Include the seeds and $h=10q_*$
fresh points $H_0$ among the $s$ auxiliary points before allocating
private targets. Join every distinguished $a$ to $H_0$. Keep each
undesignated $a$'s two private contacts. At designated $a_j$ drop both
private contacts, **keeping** those two neutrals, and join it to
$M(B_j)\cup E^*\cup\{f\}$. Here $E^*$ contains all $2r$ markers $e_{ib}$.

* In the old cores the guard triangles use the two designated $h$ points
  of a guard. The other triangles through a core use a small-column pair
  and its opposite link, a same-bit opposite-state pair and a copied link,
  or a small-column point and its two original links. A same-state edge
  has no common $h$ neighbour. The guard misses the common link of its
  two targets, the small-column pair has distinct own bits, and the
  same-bit pair has a large column, excluding a fourth neighbour.
  In the last triangle the two states seeing the link pair are nonadjacent.
  The root triangles complete the list outside seeds. The colours in 20
  split each type. Every own-bit contact has an opposite-state partner
  in a large column, so copied marked contacts remain marked.
* Before the new joins a private target misses its neutral's chosen links.
  Opposite classes see disjoint shores and opposite neutrals sharing a
  target are nonadjacent. The extra $p_i n$ edge has no common neighbour
  since $p_i$ otherwise sees only its root and $n$ sees no root.
* Removed private contacts were bare. The new neighbours in $H_0$ miss
  one another, the markers, the free rectangle and every seed vertex
  other than distinguished vertices. They miss both retained private
  contacts at each undesignated $a$. The markers and $f$ are mutually
  independent and free neutrals have no auxiliary target. Free neutrals
  are independent even across classes. No added neighbour meets an
  internal seed neighbour of $a$, and no two distinguished vertices
  are adjacent. This excludes triangles using one or several new edges.
  Thus there is no change of marking on retained edges or new K₄.

Every edge-minimal noncolourable witness lies in one seed, since the
other marked part has a signing and triangles do not cross. **Every
marked spoke** of an intact seed occurs in each such witness in that
seed. Removing the spoke removes an incident clause, so a solution
after removing that clause extends the fixed signing to all remaining
spokes. This makes the graph of that seed colourable. Consequently
$d_m=9$ at every intact distinguished vertex, counted into the current
live set. All its bare neighbours survive throughout the route.
The exact bare degree there is $h+2$ undesignated and
$h+2|B_j|+2r+1$ designated. Every other live vertex has $d_b=2$ and
$d_m\le q_*-1$.

By [Baseline](../../../Cap18Research/Lean134/sources/Baseline.lean)
and [AdaptiveCap](../../../Cap18Research/Lean134/sources/AdaptiveCap.lean)
the payment is $4d_b+2d_m$ and the adaptive score to **minimise** is
$2C+8-2d_b-3d_m$. The smallest distinguished bare degree wins both
comparisons against every ordinary live point as soon as
$2h>3(q_*-10)$. Even $h=\lfloor3(q_*-10)/2\rfloor+1$ works in place
of $10q_*$. Among distinguished vertices both rules favour the
largest remaining $|B_j|$ first, exhausting designated copies before
the others. A failed first trial in
[Trace19](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean)
costs no step. Each actual deletion makes exactly one seed colourable
and leaves the others intact. Thus $k=r+t-1$ nonterminal deletions
precede one terminal deletion, regardless of ties. The total payment is
$$
 18(r+t)+4\left[r(h+2)+\sum_j(h+2|B_j|+2r+1)\right]
$$
and the total inactive marked credit is zero. This uses the adaptive
rules together with a colourable terminal remainder. A bare stopping
constructor without that terminal condition would not suffice. The intrinsic floors $20,16$ for applying the paid walk
theorem are the same inputs as in 20. No new compilation is claimed.

## 3. Ambient versus terminal accounting

Write $c=75r+s$ and $C=c+r$. Each neutral class has
$40r+s+2r+r=43r+s$ vertices. In each core eight bare pairs and
24 guards permit at most 32 safe vertices. A deficit $\delta$ from
32 covers at least the number of opposite links selected in that
block. Indeed index slots by the state-zero end $(b,j)$. A chosen
zero forces zero at any occupied $(1-b,\bar k)$ when
$\max(j,k)\ge2$ and the corresponding guard is present, by its
triangle. On the large slots this is a bidirected square and each
small slot attaches both ways to two large slots. Deleting one
arc or one slot leaves strong connectivity. At loss zero or one
all occupied slots therefore have one state. Both small columns
forbid their opposite links by triangles, except possibly one
damaged column when a slot is lost. Larger losses suffice directly.

Consider the off-boundary part $I$ of a safe set. With both neutral
classes present their total is at most $2r$ by the isolated missing
pairs and missing free rectangle. With both or neither,
$|I|\le64r+s+2r=c-9r$, enough even for five vertices per boundary.
Otherwise let $N_A$ be the sole class, $l$ its number of missing free
labels and $b_i$ the deficit in $K_{Ai}$ plus the number of missing
reserved neutrals at $i$ in $N_A$. Each chosen opposite-core or
auxiliary point apart from designated vertices excludes its own
distinct private neutral. If $X$ indexes the designated vertices
**in** $I$, this gives
$$
 |I|+\sum_i b_i+l-|X|\le c,\qquad l\ge |B(X)|\ge |X|.       \tag{2}
$$
Each old boundary contributes at most $1+b_i$ by the bare root
pair, own-bit reserved neutrals and opposite-link deficit. This
proves the full safe cap. After the deletions take $X=\varnothing$
and keep $s,c$ unchanged. Independence on either old side implies
safety. In a comparison with designated vertices added separately,
count $I$ **without them**, so there is no $-|X|$ in (2). Their
selection still forces the missing labels. One cannot count this
saving a second time.

For sign $\sigma$ use $F_A$ consisting of $N_A$ and every guard and
state-$\sigma$ point in the $A$ cores. Guards see that state only
in the other sign. Same-state small-column edges also have that
other sign. These $c$ points are independent, and adding the roots
gives equality. For $A=R$ swap the private neutral $n$ targeting
$q$ for $q$ itself. Otherwise use $F_B$ unchanged. Every point of
the resulting $F'_A$ belongs to the $A$ row union at every block
by copying, neutral choices and the contacts of $q$. It can take
either endpoint per root pair. With one boundary omitted, the
other $r-1$ pairs therefore give a top avoiding any given independent
outside set. Conversely each of those pairs lies outside and hits
every top. Omitting both endpoints costs another unit by the old
boundary bound and (2), with ample slack in the both/neither case.
Thus all four local minima are two with no independent hit.
Each $p_i$ has neighbours $o_i,n$ on both sides.

In fact the Hall condition on $B$ is necessary for safe cap $C$.
For any $X$, start with $F_B$ and all roots, omit its free points
in $B(X)$ and take the corresponding $a_j$. They meet no chosen
seed neighbour, marker or point of $H_0$. The resulting safe set
has size $C+|X|-|B(X)|$. Together with (2) this gives the exact
ambient maximum even without the condition.

## 4. Exact projected comparison

Fix either side of the displayed signing. Keep the projected rows
of 20 Examples (9) with bit zero at $x$ and one at $z$, lists
$\varnothing\ne L_i\subseteq[r]$, a simple block graph $\Gamma$
and one orientation of each edge. Use the direct internal graph
with or without $xv$ independently at each block. Add the designated
vertices with the bare rows above. Here $N$ is the order after all
$r+t$ deletions and $P$ omits all $6r$ boundary labels from that
remainder. Keep $J$ induced. The minimum independence number
at order $N+r+t$, allowing every triangle-free choice of interblock,
extra-to-site and extra-to-extra edges, is
$$
 C+\max_{\substack{A\text{ independent in }\Gamma\\
                 X\text{ a set of designated indices}}}
 \left(|A|+|X|-|L(A)\cup B(X)|\right),\qquad
 L(A)=\bigcup_{i\in A}L_i.                                  \tag{3}
$$
The formula also holds without live seeds, omitting $H_0$ and
using just $M(B_j)\cup E^*\cup\{f\}$ as extra rows. With distinct
singleton labels $D_0$, maximising first in $X$ recovers exactly
$|A|-|L(A)\setminus D_0|$ as the excess for $A$ in Debt (1).

**Upper bound.** The projected $v$ row is empty. The $y$ row has
$f$ and the markers outside its block, hence misses its own anchors
and $t$'s guards. The $u,w$ rows consist of the corresponding
bit contacts in $K_{Bi}$ (zero and one respectively), a distinct
bit-zero $R$ guard each, $f$, markers and $M(L_i)$. The $u$ row
uses all $E^*$, the $w$ row all except $e_{h1}$ for arcs $i\to h$.
Each contact set in $K_{Bi}$ is independent as part of an old
neighbourhood. The other pieces have no edges to it or each other
in the row. The guards at $t$ are distinct from these contacts
and guards. The extra rows are independent by §2.

Use no further edges on the extras. For any derangement $\pi$ add
$y_iv_j,y_it_j,v_iy_j,v_iu_j$ for $j=\pi(i)$, and $w_i z_h$ on
each arc $i\to h$. Rows at the last pair miss each other since
$e_{h1}$ is omitted, the free $R$ points and $R$ guard see bit zero,
and the $B$ contacts of $w_i$ see no $R$ vertex outside block $i$.
The cross graph is the disjoint union on types of two bipartite
graphs. In a fixed other block the cross neighbours at $y,v$ are
contained in $\{v,t\},\{y,u\}$ respectively, and the other types
have at most one each. This excludes triangles including on
permutation two-cycles.

For a sole-class trace the charge $b_i$ covers one if any of
$x,z,u,w,t$ is taken, two for $t$ or any of $xz,uw,xw$.
In the $R$ region these use distinct reserved points or guards.
In the $B$ region $x,u$ cost bit zero and $z,w$ bit one in the
core, since missing the respective contact sets allows the
corresponding old links simultaneously on that core. The row
at $t$ costs two guards in either region. Only the unchanged
core graph is used here.

Above $1+b_i$ only $yv$ and $xzuw$ can overrun, each by at most
one. Every other independent pair costs one or more. The triples
$xzu,xzw,xzt,xuw,zuw,yuw$ and possibly $xvt$ all cost at least
two. The only four-set is $xzuw$. Each $yv$ takes its distinct
successor's unit. The successor can use only $x,z,w$, so an
overrun there above $b_i$ requires $zw$ or $xzw$ and is at most
one. Thus the site count is at most $r+\sum_i b_i+|A|$, with
$z_i,w_i$ selected for each remaining overrun $i\in A$. The arc
edges make $A$ independent. For selected extras $X$, we now have
$l\ge |L(A)\cup B(X)|$. Apply (2) without the designated term and
add $|X|$. Both or neither class leaves room for $4r+t$ sites and
extras. This proves the bound.

**Lower bound against every allowed set of edges.** For each $A,X$
start with $F_B$. Remove exactly two state-$\sigma$ contacts in
$K_{Bi}$ for each $i\in A$, one per old $R$ bit by the column
colour rule. Remove the free $N_B$ points in $L(A)\cup B(X)$.
Take $xzuw$ in $A$, $y$ elsewhere, and the extras in $X$.
This misses every selected row. Between blocks, anchor pairs
share a private marker in $Z_*$, the types $u,w,y$ share $f$,
and cross pairs of these types with anchors share the corresponding
$e_{hb}$ except possibly $w_i z_h$ on an arc. That exception cannot
occur in the selection. Every extra shares $f$ with every other
extra and with $u,w,y$, and shares $e_{ib}$ with each selected
anchor. Each such common point bars the edge by triangle-freeness,
even when the point is absent from the trace. The resulting set has
size
$$
 c-2|A|-|L(A)\cup B(X)|+4|A|+r-|A|+|X|,
$$
proving (3). This argument uses no solver or restriction to the
upper construction's crosses.

**Consequences.** At cap $C$ the exact condition is Hall's condition
on the designated menus together with the lists of each independent
block set, separately for each such set. Indeed all subsets of an
independent block set are independent. For $r=2$, empty $\Gamma$,
$L_i=\{i\}$ and a single reservation $\{0\}$, taking $A=\{0\}$
and that extra gives $C+1$. Without the extra this is a $C$-set,
every selected site forbidden to the extra. The batch and the
induced extension each work alone. With distinct singleton lists
$L_i=\{i\}$ and empty $\Gamma$ the loss is exactly $t$.

For a strict improvement take $\Gamma=K_2$, $L_i=\{i\}$ and one
designated vertex. Either singleton reservation fails by taking the
corresponding block. The fixed row containing **both** free pairs
works. More generally, if each $B_j=[r]$, the excess in (3) is
$$
 \max\left\{\max_{A\text{ independent}}(|A|-|L(A)|),
                  \ \alpha(\Gamma)+t-r\right\}.
$$
Use $X=\varnothing$ or all extras. This is optimal over choices of
menus because enlarging them can only decrease (3). Changing these
menus in the bare-spoke model changes the host contacts.

## 5. What is preserved

With the **old** boundaries, adding just the designated bare rows
keeps the old side induced and gives cap $C$ by (2) and Hall. This
also works with all $r$ undesignated rows restored at once. Each
such vertex spends its own private neutral. In the both/neither
case the signed old boundary contains a perfect matching, so at
most $3r+(r+t)$ further points are needed. The new vertices are
independent with independent neighbourhoods. This reaches
$N+r+t$ on either unchanged side for every list choice.

For the clause version on either fixed sign, at each designated
seed use a solution after removing a clause of that sign. Its
chosen neighbours induce just the failed edge. Erase that edge
inside $P$, so $J$ changes. Bare neighbours miss those marked
neighbours, the designated seeds are distinct, and no projected
site row meets a seed. This excludes all new triangles. Counting
each remaining seed vertex by its private neutral still works
irrespective of erasures, since (2) used no independence bound
inside the seeds. The lower witness used no surviving seed point.
Thus (3) and the separate old-boundary cap survive these edits.

The ambient construction establishes one terminal signing, both
sides, and the same deletions up to order for every adaptive tie
choice. It gives no obstruction for freely chosen rows, arbitrary
signings or arbitrary live choices. A general walk still lacks a
guaranteed family of compatible boundaries and exterior contacts.
