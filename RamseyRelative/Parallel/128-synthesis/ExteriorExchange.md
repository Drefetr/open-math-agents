# Changing the exterior selection by a matching exchange

[TwoRecordExterior](TwoRecordExterior.md) returns points of a fixed
opening against a surviving exterior selection $S$. Here we also
bring in fresh exterior points. The price of clearing their blockers
is a **dual matching rank**. In particular, a set of individually
expensive omissions can earn a discount only when made together.
The example in §4 needs arbitrarily many fresh points before there
is any improvement, even with unrestricted direct record returns.

## 1. Exact response to omissions

Use one $K_4$-free graph $G$ of safe rank $C$. Safety excludes
bare edges and triangles, with witnesses frozen in $G$ unless
explicitly stated otherwise. Let $W$ be the union of mutually
anticomplete records (bare edges or triangles), and $S$ a safe set
off $W$. Fix any policy as in [§2](TwoRecordExterior.md) of the
preceding note. Choose a proper subset $P_i$ of each record,
allowing empty options. For every forbidden clique of $P_i\cup S$
meeting $P_i$, pick one of its points in $S$. Call the set of
these picks $D_i$.

On the left put $|P_i|$ copies of row $i$, each joined to $D_i$
on the right. Write $p=\sum |P_i|$, and $r(B)$ for the maximum
matching size into $B\subseteq S$. Put
$$
 g=p-r(S),\qquad
 R(X)=|X|+r(S-X)-r(S),\qquad \delta=C-|S|-g.                 \tag{1}
$$
If $X$ must be omitted from $S$, the best size certified by
this policy is exactly
$$
                      |S|+g-R(X).                            \tag{2}
$$
Indeed, returning rows $J$ requires paying for the union of their
picks outside $X$. The maximum of returns minus this cost equals
$p-r(S-X)$ by matching deficiency. For completeness, a matching
bounds every deficiency by the unmatched count. Starting from all
unmatched left vertices of a maximum matching and following
alternating paths gives a left set attaining that bound, since
all its neighbours are matched back into it. Including every copy
of a represented row only increases deficiency. This proves (2)
and $\delta\ge0$. No multiplicity bound is needed.

The number $R(X)$ is the maximum number of points of $X$ left
unused by **one** maximum matching into $S$. Start with a maximum
matching into $S-X$ and augment into $S$, keeping all previously
matched right points occupied. No matching can use more than
$r(S-X)$ points outside $X$. This proves the interpretation
and identifies the dual transversal matroid rank. In particular
all points used by every maximum matching can be removed together
at zero cost. For one-point rows and multiplicity two,
$R(X)=|X|+g-g_X$ where $g_X$ counts unflagged trees after
erasing the edges and flags labelled by $X$.

## 2. Bringing fresh points through the matching

Take any safe $T$ disjoint from $S\cup W$ and anticomplete to
the chosen options. Project every forbidden clique crossing $S,T$
onto any one crossing pair. Write $N(B)\subseteq S$ for the
neighbours of $B\subseteq T$ in this projection. Then the
gain over $|S|$ obtained by reoptimizing both the old rows and
the fresh subset is
$$
       g+\max_{B\subseteq T}\bigl(|B|-R(N(B))\bigr)
       =p+|T|-\nu_{\rm joint}.                               \tag{3}
$$
Here $\nu_{\rm joint}$ is the maximum matching after adding the
projected rows of $T$ to the old rows. For fixed $B$, (2)
applies with $X=N(B)$. All actual crossing conflicts have been
covered, since no clique meets a returned option and a fresh point.
Applying matching deficiency to all rows gives the second equality.

This is exact for the fixed projected requirements. Maximizing
also over projections and policies gives the actual optimum on
$S\cup W\cup T$ when $T$ is anticomplete to $W$. For any safe
answer choose its record returns, pick omitted blockers and
project each crossing conflict onto a pair containing an omitted
point. This last step includes triangles with two fresh points.
For a general $T$ the displayed test still applies to policies
whose options avoid all its neighbours.

Consequently, starting with **any** maximum old matching, at least
$|T|-\delta$ fresh rows have simultaneous vertex-disjoint
augmenting paths to unused slots of $S$. Indeed (3) is at most
$C-|S|$, so $\nu_{\rm joint}\ge r(S)+|T|-\delta$. In the
symmetric difference with a joint maximum, every size-increasing
path starts at a fresh row by old maximality. There are at least
the claimed number. This holds for *every* projection. Different
$T$ may need different paths.

For the actual reduction let $H=G-(W\cup Z)$ for a common
deletion $Z$ off $W$. If every maximal intrinsically safe $S$
of $H$ of size above $C-d$ admits gain at least $d$ in (3),
then $H$ has rank at most $C-d$. Such an $S$ is originally
safe, and the comparison in (3) takes place entirely in $G$.
The fixed output costs $|W|+|Z|$, affordable at most
$\Delta_d(C)=M(C)-M(C-d)$ at first failure, where $M$ is the
triangle-free Ramsey order. One can use fresh points even from
$Z$ in the comparison.

## 3. A smaller-cap bound simultaneous over all responses

Fix the policy and now project across $S$ and **all** vertices
$V$ outside $S\cup W$ anticomplete to the options. There is no
safety requirement on $V$. For any $X\subseteq S$ put
$$
 A_X=\{v\in V:N(v)\subseteq X\}.
$$
Every originally safe subset of $A_X$ can accompany the same
response (2). Thus at a least failing cap, for $\delta+R(X)<C$,
$$
                     |A_X|\le M(\delta+R(X)).                 \tag{4}
$$
Indeed the intrinsic safe rank of $G[A_X]$ is at most the
original frozen rank there. This gives a smaller-cap comparison
even when the fresh vertices have arbitrary internal contacts.
Equivalently one can include **every** vertex of $V$ whose
addition does not increase $R(X)$ when its projected neighbours
are adjoined to $X$. Their combined neighbour union costs no
more, by rank submodularity. To see submodularity directly, the
right sets covered by matchings have augmentation by symmetric
difference. Extending a basis of an intersection first to a
basis of one set and then of the union proves submodularity of
$r$, hence of (1) by complementation.

There is a useful projection-free version. Take all $v\in V$
safe individually with $S-X$. On them form a graph joining two
points if they complete a triangle with $S-X$. **Every independent
set of this graph has order at most the right side of (4).**
Indeed its originally safe subsets can all accompany (2).
This charges only actual mixed triangles after the omissions.

At the scale of [TwoRecordExterior §3](TwoRecordExterior.md),
take any of its $|S|=C-d+1$ witnesses. The whole region off
$S\cup N_G[W]$ has lost at most $C+3b(C+1)$ points. Put
$D=\lceil K\sqrt{bC\log C}\rceil$ for a sufficiently large
absolute constant $K$. By the same Ramsey growth and disjoint
union bound as there, $D=o(C)$ and
$M(C)-M(C-D)\ge M(D)>C+3b(C+1)+bC$.
Greedily extract $b$ disjoint safe sets of size $C-D+1$ in
this region by smaller-cap comparison after removing previous
sets. Each works for every old policy. On each, even after
prescribing the initial old matching and all projections, at most
$d-1-g$ fresh rows can miss the simultaneous paths of §2.
Here $d=o(b)$, much smaller than the loss $D$ in finding the
fresh sets. This does not route different sets at once.

## 4. A funded separation with an unbounded simultaneous exchange

For $h\ge3$ take bare record edges $a_i b_i$ for $1\le i\le h$.
Add points $x_i$ adjacent to $a_i,a_{i+1}$ for $i<h$, and
private points $f_i$ at $a_i$ and $y_i$ at $b_i$. Add $h$
fresh points $z_i$ adjacent to $f_i,f_{i+1}$ cyclically.
There are no other edges. This is triangle-free with exterior
multiplicity at most two. Off the records we have isolated
$x,y$ points and an even cycle, of total rank $3h-1$.

Take the maximum $S$ with all $x,y,f$. Direct gain is zero.
Even after prescribing some fresh points and omitting their
neighbours $X$ among the flags $f$, the best extra record gain
on what remains is exactly one if all flags are gone, zero
otherwise. Indeed any proper nonempty subset of the $a$ path
pays at least its size in incident $x$ points, and each $b$
pays its own $y$. All $a$ together pay $h-1$ plus the remaining
flags. In particular the all-$a$ policy has
$$
                     R(X)=\min(|X|,h-1)
$$
on the flags. Every nonempty proper fresh subset $B$ sees at
least $|B|+1$ flags around the cycle, so even with arbitrary
record choices it gains at most zero. All $h$ fresh points
together gain one. These calculations exhaust the graph since
every answer uses some subset of the $z$ points. Its rank is
$3h$. Even the first neutral single swap on the exterior cycle
alone is impossible from $S$.

Every maximal exterior selection includes all $x,y$. Add all
missing $z$, remove all selected $f$ and all $x$, and return
all $a$. The result has size $3h$, hence gains at least one.
This is allowed by (3). For $m$ disjoint modules choose $m$
large enough that $M(m)>2mh$ by Ramsey growth. Deleting the
records costs $2mh<\Delta_m(3mh)$ and lowers rank by $m$.
Starting from the all-flag maximum in every module requires
**all $mh$ fresh points** for this gain. These controls lie
below first-failure order. They separate the two tests on the
same opening, without excluding other reductions.

[Checks](exterior_exchange.py) test the matching formula against
direct optimization, including triangle blockers and double
returns, and verify the cyclic controls. The outstanding existence
step is to force a shortage of simultaneous paths for some
affordable opening and every oversized surviving maximum, or
otherwise exclude those maxima. The per-selection bounds alone
do not do this.
