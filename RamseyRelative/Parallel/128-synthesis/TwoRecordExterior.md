# Returning through an exterior of multiplicity two

The [shared bank](SharedTipBank.md) gives many near-maximal
layers. Here we choose **fresh** records for their common return,
away from the layers. This change permits a bound on the **whole
remaining graph**. After one affordable deletion, each exterior
point can touch at most two records. No contacts between records
remain. We keep all the exterior edges.

For one point per record the exact gain against a surviving
selection is a count of tree components, optimized over choices
and projections. The exterior selection need not be fixed when
the graph is built. At a first failure, one nearly full list of
records must simultaneously resist all short exchanges on a
growing family of disjoint exterior selections. Section 5 shows
why both long exchanges and changing choices matter for funding.

## 1. A physical opening

Let $G$ be four-clique-free of safe rank $C$, order $n$. Safety
excludes bare edges and triangles. A record is an original
forbidden clique, of size two or three. For an arbitrary region
$U$ of order $u$ start with a pool $P$ outside $U$ whose points
have at most $A$ neighbours in $U$. Take any maximal packing of
disjoint records inside $P$. Its size $N$ satisfies
$3N\ge |P|-C$ since the remaining points are originally safe.
All conflicts are tested in $G$.

For $2b\le N$, sample $2b$ records uniformly without replacement.
The expected number of adjacent record pairs is at most
$$
              E_1=\binom{2b}2\,3C/(N-1).
$$
Indeed the maximum degree in $G$ is at most $C$ by neighbourhood
safety. The expected number of vertices meeting at least three
sampled records by adjacency is at most
$$
              E_2=n\binom C3 (2b/N)^3 .                         \tag{1}
$$
This counts physical points and uses a union bound on triples of
distinct records. If $E_1<b/3$, with positive probability fewer
than $b$ pairs clash and at most $3E_2$ points have excessive
multiplicity. Delete one record per clash from the sample and trim
to $b$ records $K_i$. They are mutually anticomplete. Write
$W=\bigcup K_i$ and let $Z$ consist of points outside $W$ adjacent
to at least three retained records. Then
$$
                 |W|\le3b,\qquad |Z|\le3E_2.
$$
The exterior $H=G-(W\cup Z)$ has the claimed multiplicity.
The common remainder $U'=U-(Z\cup N_G(W))$ loses at most $3bA$
points, since $Z\subseteq N_G(W)$. Every originally safe mixture
in $U'$ can take any proper subset of each $K_i$ at once.
For bare records this means at most one point and for triangles
at most two. No one needs to choose the same points for different
mixtures.

## 2. Exact adaptive extension over the whole exterior

Take an intrinsically safe $S$ of $H$. We compare it back in
$G$, possibly omitting points of $S$ before returning points of
$W$. Choose a nonempty proper subset $P_i$ of each record as
an option. List the exterior parts of every original conflict
inside $P_i\cup S$ meeting $P_i$. These blockers are singletons
or pairs. In particular two points of a triangle record can
generate a singleton together. Pick one point per blocker,
allowing repeated picks. Let $D_i$ be the set picked for $i$.

Make a multigraph on the records. For each $x\in S$ picked by
two records draw an edge between them, labelled by $x$. A point
picked by just one record puts a flag at that record. An unused
point does nothing. Multiplicity two ensures these are all cases.
Parallel edges count separately. For a record subset $J$, let
$c(J)$ count all edges with at least one end in $J$ and all
flags there, each once.

The maximum net gain over $|S|$ from an originally safe subset
of $S\cup W$ is exactly
$$
      \max_{\text{options and picks}}\ \max_{J\subseteq[b]}
                  \left(\sum_{i\in J}|P_i|-c(J)\right).            \tag{2}
$$
Indeed omit $\bigcup_{i\in J}D_i$ from $S$ and add the indicated
options. The union of omissions has order $c(J)$, and no original
conflict touches two records. Conversely take any safe answer,
use its actual nonempty returns as options and pick an omitted
point of each of their blockers. Unused records can be filled
arbitrarily. This proves equality. For fixed options and picks
the inner maximum is also total option size minus maximum flow:
use source arcs of capacity $|P_i|$, infinite arcs from records
to their picked points, and unit arcs from points to the sink.
Take the source-side records of a minimum cut.

**One point per record.** With this restriction the inner maximum
is just the number of connected components which are trees
without flags, including isolated unflagged records. A whole
such component gains one. A proper nonempty subset of a connected
component pays at least its size: each induced piece pays a
spanning tree and a boundary edge. A full component with a flag
or cycle also pays at least its size. This proves the assertion
for arbitrary component orders. The outer optimization in (2)
is still required.

Let $g(S)$ denote either (2) or its one-point version. A
sufficient test for $s(H)\le C-d$, $1\le d\le C$, is
$$
           \min_{S\text{ maximal intrinsically safe in }H}
                            g(S)\ge d .                           \tag{3}
$$
Indeed $|S|+g(S)\le C$ by returning to the original graph.
One may ignore selections already of size at most $C-d$.
The funded price is
$|W|+|Z|<\Delta_d(C)=M(C)-M(C-d)$, with $M$ the triangle-free
Ramsey order. Include any earlier physical losses in this price.
The output is fixed across all selections.

## 3. The scale in a first failure

Use a least failing cap and let $U$ be the selected union in
[SharedTipBank](SharedTipBank.md), taking $g=\log\log C$ there.
Write $q$ for its number of layers, so $q=C^{o(1)}$ dominates
every fixed power of $\log C$ and $u\le qC$. Use
$$
        b=\lfloor C/q^3\rfloor,\qquad d=\lceil b/q\rceil,\qquad
        r=n-M(C-d).
$$
One can take the pool inside any prescribed fixed positive
fraction of $G$ outside $U$, with $A=O(q\log C)$: discard vertices
above twice the average bound from at most $uC$ incidences.
Then $N=\Omega(n)$ and $n=\Theta(C^2/\log C)$ as in that note.
With $L=\log C$, (1) gives
$$
 E_1=O(bL/q^3)=o(b),\qquad E_2=O(C^2 L^2/q^9),\qquad
 r\ge M(d)=\Omega(C^2/(q^8 L)).
$$
The last inequality uses disjoint union and
[classical Ramsey growth](https://arxiv.org/abs/1302.6279).
Thus $|W|+|Z|+u=o(r)$, even $o(M(d))$, and $3bA=o(C)$.
Every original layer retains $C-o(C)$ points in $U'$. The
extension to $U'$ uses original safety; no claim that deleting
$Z$ keeps the old support bank is necessary.

The cubic charge is important. Applying the same estimate to all
points hitting **two** records would cost $O(b^2 L)$, above the
guaranteed scale $M(d)$. We leave those contacts in the graph
and price their shared omissions exactly in (2).

## 4. One common obstruction on disjoint exterior selections

Even after avoiding any further set of at most $r/4$ points in
the exterior, and avoiding all $U$, there are
$\lfloor r/(4C)\rfloor=C^{1-o(1)}$ disjoint selections $S$ of
size $C-d+1$. Choose them in order by smaller-cap comparison
after deleting the preceding selections, since the total loss
is less than $r$. Each remains intrinsically safe in $H$.
On every such $S$, (2) is at most $d-1$ for **all** policies.

More strongly, fix $s\ge1$ integral. On a given $S$ call a
group of at most $s$ records improving if some choices and
omissions on this group give positive net gain. A disjoint
family of improving groups has at most $d-1$ members. Indeed use
their actual returns together and the union of their omissions,
which only saves cost. The union of a maximal such family
therefore excludes at most $s(d-1)$ records and hits every
improving group of size at most $s$.

Consequently on **any** $h$ of these selections, after excluding
at most $hs(d-1)$ records from consideration, the same remaining
indices satisfy simultaneously
$$
           \left|\bigcup_{i\in J}D_i\right|
                      \ge\sum_{i\in J}|P_i| \quad (|J|\le s)       \tag{4}
$$
for every selection, every option list and every projection.
For example $h=s=\lfloor q^{1/3}\rfloor$ leaves $b-o(b)$
common records and both parameters dominate every fixed power
of $\log C$. In the one-point version no unflagged tree of order
at most $s$ can be isolated even by rechoosing the points of
all blockers. Every single alternative must be blocked on each
of the $h$ selections. Any pair blocker in a selection has an
actual second tip outside $W$, by intrinsic safety in $H$.
No common choice of that tip across selections is assumed.

For example fix a one-point policy on the remaining records.
From any record in a component of size at most $s$ there is a
path to a flag or a cycle. A cycle of $j$ records gives an actual
cycle of length $2j$ alternating their chosen vertices and the
distinct selected exterior points used as edge labels. This
includes parallel edges at $j=2$. A flag means one record
picked that point, not that the point has just one neighbour.

This is an obstruction to a funded test on the entire exterior.
It does not force the required gain $d$. In particular, sparse
overlap alone is compatible with long dependencies.

## 5. A funded family needing long, selection-dependent exchanges

Take $r$ independent copies of the following module, using $r$
here for a copy count. In one module take $h\ge4$ mutually
anticomplete bare records $a_i b_i$. The exterior has two sides,
each of size $2h-1$.

* On the left a point $x_i$ sees $a_i,a_{i+1}$ for $i<h$,
  and $y_i$ sees just $b_i$ for $i\le h$ among the records.
* On the right reverse $a,b$ with points $x'_i,y'_i$.
* Each side is independent. Join opposite sides except where
  their points have a common record neighbour.

The graph is triangle-free and every exterior point touches at
most two records. A mixed independent exterior selection has at
most two points on either side, because each point misses at
most two on the opposite side. In fact mixed selections touch
only $a$ points or only $b$ points: every selected cross pair
must have a common neighbour and each point sees only one type.
All $h$ opposite options are free. Thus even adding $h$ returns
gives at most $h+4\le2h$. A one-side selection can be bounded by
working on the full side. On the full left the $a$ options give
a path of $h$ records, no flags, and gain one. To gain anything
one must return **every** $a_i$. A proper nonempty subset of
the path costs at least its order in incident $x$ points, and
every $b$ costs its own additional $y$. The right side reverses
the conclusion. Thus the module has rank $2h$ and its exterior
rank is $2h-1$.

Across the $r$ modules, each of the $2^r$ exterior maxima forces
a different full pattern for gain $r$. No collection of smaller
positive exchanges on those same selections can replace the
paths. This concerns comparing by omissions and record returns,
without adding new points from the opposite exterior sides.

To see strict funding for arbitrary $h$, take $r$ large enough
that $M(r+1)>2rh+1$. Choose $C$ sufficiently large along a
sequence with $\Delta_{1+r}(C)=o(C)$, by summing fixed-length
jumps as in [PairElimination §3](PairElimination.md). Put
$k=\Delta_{1+r}(C)-2rh-1>0$. Add a disjoint $K_{k,k-1}$
and pad to rank $C$ with disjoint edges. Opening one seed on
its larger shore by removing its closed neighbourhood costs
$k$ and drops the rank by one. Removing all the records now
drops it by another $r$ at total cost
$$
                        k+2rh=\Delta_{1+r}(C)-1.
$$
Every maximal exterior selection gains at least one per module:
mixed modules have all opposite options free, and the full
sides require the computed paths. The controls are below
first-failure order. This is a separation at the given opening
and depth, not a claim that every other reduction fails.

[Checks](two_record_exterior.py) compare the exact formula with
direct returns, test simultaneous small groups and check the
path family.
