# Arbitrary hitting sets in the traces of both terminal sides

The one-pair construction in [Release.md](Release.md) admits the
following strengthening. The admissible sets of new chords can encode
**every finite hitting-set problem**, with positive integer costs. The
encoding works simultaneously on both actual terminal sides of every
live route. All comparison statements here keep the old guard incidences.
We make no hardness assertion about unrestricted Ramsey comparison.

## Theorem

Fix $d\ge1$. For each of $d$ copies choose a nonempty family
$\mathcal A$ of nonempty subsets of $[r]$, and costs $h_j\ge1$ for
$j\in[r]$. Write $h(S)=\sum_{j\in S}h_j$, $L=\max h([r])$ over
the copies, and $\tau=\min\{h(S): \forall A\in\mathcal A,\ S\cap A\ne\varnothing\}$. Data, including $\tau$, may differ by copy.

There is a K₄-free noncolourable host of safe number $C$ such that
every live route deletes one core vertex $x$ per copy. In each copy
name the possible chords $xz_{x,j}$ for $j\in[r]$. Give each root
a nonnegative budget $b_x$ of omitted incident bare edges.

* For $b_x\le L$, the set $S_x$ of chords used costs at least $h(S_x)$
  omissions. At cap $C$, it must hit every member of its own family.
* Conversely **any** hitting sets of costs at most the respective
  budgets suffice, with exactly those chords and exactly those costs.
  The construction uses the same new neighbourhoods on either old
  side, with all of that side's old edges unchanged.
* With arbitrary budgets the least possible independence number is
  $C+|\{x:b_x<\tau_x\}|$. With budgets at most $L$ and exact chord
  sets $S_x$ prescribed within those budgets, it is $C$ plus the
  number of non-hitting sets $S_x$.

The lower bounds allow arbitrary changes of all old edges besides
the old guard incidences. For budgets above $L$ we do not assert that
the specified chords are necessary.

## Construction and proof

Use the vertex-minimal K₄-free Ramsey seed $R$ from [Release.md](Release.md)
of order $q$ and triangle count $t$. In a given copy, use one leaf
$y_{T,A}$ for every pair of a core triangle $T$ and $A\in\mathcal A$.
Use the same internal-node construction on these $\ell=t|\mathcal A|$
leaves. Keep markers $p_u$ joined to $u$ and to each leaf with
$u\in T$. At $u$ add $r$ adjacent pairs $w_{u,j},z_{u,j}$. Join
$w_{u,j}$ to $y_{T,A}$ exactly if $u\in T$ and $j\in A$.

Only the core contains triangles. The safe cap per copy is

$$
                       B=(r+1)q+\ell-1 .
$$

There are $(r+1)q$ disjoint bare pairs outside the tree count,
including $u,p_u$. A selected leaf costs one such pair since a
safe set must omit a member of its triangle and all three markers.
This offsets the one possible tree bonus. All markers, all $z$ and
one member of every internal pair attain $B$.

Apply the guard construction to the disjoint union $X$ of the copies.
Use $2L+1$ repetitions for all singleton and ordinary nonedge rows.
For each special nonedge $uz_{u,j}$ use $h_j$ repetitions. Again
$P$ is independent, complete to the guards, and has their cardinality
$M$. The cap is $C=M+\sum B$. The proof of one deletion per copy
in [Release.md](Release.md) applies unchanged.

**Lower bound.** Retain for analysis just the old vertices of $X$,
$P$ and the roots with $b_x\le L$. Every nonedge among these stays
a nonedge except possibly the special chords at those roots.
Indeed ordinary pairs still have a common guard even if both
endpoints lose $L$ incident edges. Old special nonedges still have
an old guard. Adding $xz_{x,j}$ forces the loss of all $h_j$ spokes
to its own row, and these sets of spokes are disjoint for different
$j$. Thus all deficient roots are among the retained ones and have
non-hitting chord sets.

In any retained copy with a non-hitting set $S_x$, choose
$A\in\mathcal A$ disjoint from $S_x$. The core comparison, restricted
to the core alone, is a triangle-free subgraph of $R$. It misses all
three edges of some triangle $T$. Take the following independent set.

* Take $T$ and every marker outside $T$.
* Take the $\ell$ tree vertices obtainable with just the leaf $y_{T,A}$.
* Take every $z_{u,j}$ except that at $u=x$ and $j\in S_x$ take
  $w_{x,j}$ instead.

The replacements do not see the chosen leaf since $S_x\cap A$ is
empty. They avoid every chord used, whether or not $x\in T$. This
gives $B+1$. All other copies give $B$ using just old vertices. These
sets and $P$ combine independently. This proves both lower bounds.

**Upper bound.** Keep either actual side. Restore $xp_x$ and all its
guard spokes except those paid for by the chosen chords, then add
those chords. These neighbourhoods are independent by construction
and the roots are mutually nonadjacent. In the old copy with $x$
absent every independent set has size at most $B$. At equality it
either contains $p_x$, or it uses a leaf $y_{T,A}$, has $x\in T$
and takes one member of every $w,z$ pair. The latter follows because
the missing pair $x,p_x$ already consumes the whole tree bonus,
and a leaf on any other triangle would force that entire triangle
into an independent set of a good side. Consequently it contains
**all** $z_{x,j}$ for $j\in A$. A hitting set of chords therefore
blocks every such maximum. Missing a family member costs at most one
independent vertex in the copy. The outside matching costs at most
$M$. For unrestricted chord choices use a minimum hitting set wherever
affordable, and no chords elsewhere. This proves equality.

## Consequences for the recurrence

Singleton requirements $\mathcal A=\{\{1\},\ldots,\{r\}\}$ force
$r$ distinct new neighbours per root at the optimal budget. Taking
all costs one and one requirement $[r]$ instead gives a choice of
$r$ single repairs. There is a stronger separation
that keeps the entire degree and payment information aligned.

### Identical degree lists and paid routes, unbounded price gap

Take $r=6m$ with $m\ge1$ and all costs one. In the first host let
$\mathcal A$ be the edge set of $m$ disjoint six-cycles on the indices.
In the second let it be the edge set of $2m$ disjoint triangles.
Each instance has $r$ requirements of size two, and each index occurs
twice. Use the same seed, binary tree, triangle positions and number
of copies. Match the requirement positions by any bijection.
Their minimum costs per root are $3m$ and $4m$ respectively. A perfect
matching in each six-cycle gives the first lower bound, attained by
alternating indices. Every triangle needs two indices, which suffice.
These are triangles of the **index system**, not triangles added to
the host.

Here is the precise information that agrees under the resulting
labelling.

* All core and marker incidences agree, as do the internal tree pairs
  and their leaf incidences. Every leaf sees two $w$ vertices per
  vertex of its triangle. Each $w_{u,j}$ sees two leaves per triangle
  through $u$. Thus every individual vertex of $X$ has the same degree,
  and its number of special rows is unchanged. Every vertex therefore
  receives the same number of guards in both graphs.
* Match all identical rows first, including those involving core
  vertices or markers, then all remaining guards by row size. The outside
  cardinalities and degrees agree. Core adjacencies, all marked edges
  and **every bare incidence at a core vertex** agree. At every step of
  a common route the live sets, scores, degrees, payments, credits and
  available choices agree. In particular the same paid route can be
  used, without arranging favourable ties.
* Every terminal signing can be copied literally. On both sides the
  degrees of **every survivor** agree, since the only removed vertices
  are in the cores. The two independence numbers are exactly $C$ in
  both graphs, witnessed by $P$ and the marker choices. All orders,
  caps, and the sizes of all original core links agree.

### Even all trace heights on the original links coincide

In fact expose the following boundary $B_*$ in the common remainder.

* Include **all** surviving core vertices and **all** markers.
* Include every guard whose row meets $D$.

This contains every old host neighbour of each deleted root. For
each sign, every edge with at least one endpoint in $B_*$ is identical
under our labelling. The only graph changes in $X$ are leaf-to-$w$
edges, and all rows touching the cores or markers were matched
identically. All surviving marked edges are inside $B_*$.

**Claim.** For every $T\subseteq B_*$, even one containing old edges,
the heights $g_i(T)$ of [Joint.md](Joint.md) coincide across hosts.
In particular both sides give the same families of attainable projected
traces at **every** independent-set size on the union of the original
links in the two examples. We compare feasibility of traces, with
no assertion about multiplicities of the sets projecting to them.

To prove the claim fix $T$ and maximise its completion outside
$B_*$, ignoring edges inside $T$.

* If the completion omits $P$, take every unexposed guard that
  does not see $T$. This is optimal. Each additional exterior
  vertex from $X$ would cost at least its own distinct singleton
  guard, unexposed and available before that addition. The number
  of these available guards agrees by the matched boundary incidences.
* If the completion meets $P$, then $T$ must be guard-free and all
  guards are unavailable. Take all of $P$. No $w,z$ pair is touched
  by a boundary vertex in $T$. Every such pair contributes exactly
  one in an optimum, since one can always take $z$. The remaining
  choices are on the identical trees with exclusions from the same
  markers. Thus this optimum also agrees.

These cases exhaust the possibilities. When $T$ is independent in a
given side, every intermediate size from $|T|$ to the height is
attainable by taking subsets outside the boundary. Restricting the
trace to a smaller boundary simply takes the union over compatible
larger traces. This proves the claim. There is no contradiction to
the exact boundary rule. It evaluates all edits *inside* the exposed
boundary, whereas the helpful new chords leave that boundary.

### Small probes of possible chords also agree

One may even add **any fewer than $3m$ of the $z$ vertices per copy**
to $B_*$. Their incidences agree by the same matching of guard rows.
The case omitting $P$ is unchanged. When using $P$, account separately
for the exposed $z$ already included in $T$. Their partners $w$ are
forbidden. For an exposed $z$ omitted from $T$, take $w$ to obtain
the full pair contribution. Unexposed pairs still take $z$.
For each core triangle the indices of all exposed $z$ in its copy
cannot hit the whole family in either example, because there are
fewer than $3m$. Hence if even one triangle avoids the selected
markers, there is a leaf for that triangle whose label avoids all
these indices. Taking it gives the tree bonus while attaining all
pair contributions. If no such triangle exists, all leaves are
excluded in both examples. This gives equal heights again.

In particular, no fixed bound on the number of *these candidate chord
endpoints* in a trace query suffices to determine the optimum from
such profiles, even if all choices of those small queries are answered.
This conclusion does not concern probes of arbitrary other exterior
vertices or the full adjacency matrix.

At budget $3m$ per root, the first pair of sides admits joint
restoration, while the second host forces independence at least
$C+d$ even allowing arbitrary old changes that retain the guard
incidences. The gap in the required bare loss per root grows with
$m$. It concerns this constrained extension problem. Neither host
violates the Ramsey comparison. In particular it does not rule out
a degree-only *sufficient* theorem that takes advantage of the
freedom to rebuild the comparison completely.

Minimal hitting conditions can thus persist simultaneously on both
sides even with all choices of terminal colouring. The full order is
nevertheless recovered freely in this family. A proof for arbitrary
hosts must either exploit more structure, allow arbitrary rewiring,
or obtain sufficient resources without solving the local hitting
problem. The construction uses the selector and guards credited in
[Release.md](Release.md). It is independent of finite host-price tables.

## Controls

Run `python3 -B RamseyRelative/Traces/hitting.py`. The script checks
all 127 nonempty families of nonempty subsets of three indices
with each of 27 positive cost vectors. On the same small cone used by
[release.py](release.py) it builds both selector systems for
$m=1,2,3$, compressing equal guard rows by counts. It checks degrees,
the fixed incidences used in the boundary proof, and that the first
different attainable tree bonus occurs at $3m$ probes. These finite
tests do not assume the cone is a live core.
