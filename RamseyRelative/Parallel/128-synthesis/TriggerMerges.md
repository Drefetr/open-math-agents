# Automatic grouping of exchange triggers

The partition in [ExchangeBlocks](ExchangeBlocks.md) can be built
from the two banks. This removes **all** repetition costs for
nonfree entrants, including the half-size obstruction, and allows
arbitrary multiplicities of small free links. It gives a matching
without a prior bound on block vacancies or outgoing degrees.

Two obstructions remain to getting a large product of actual
switches. The first requires the same free point to be the centre
of at least three large stars at distinct source points. The
second has a packing of disjoint connected witnesses with two
disjoint recipient edges per witness. Both are in the original
graph. The estimates allow arbitrary choices throughout the merges.

## 1. Statement

In one four-clique-free graph of safe rank $C$ use the original
bare edges and triangles as conflicts throughout. Fix a maximum
$R$, a disjoint safe $T$ of size $C-d$, and write
$$
 h=\max_{Y\subseteq T}\left(|T-Y|-
        \max\{|A|:A\subseteq R,\ Y\cup A\text{ safe}\}\right)_+ .
$$
Use the cleaning of [ExchangeBlocks §1](ExchangeBlocks.md). Reserve
two disjoint remaining blockers on $R$ of any one $t\in T$ per
step until impossible. A blocker is a bare singleton or a pair
making a triangle. The owners of $j$ steps require $2j$ omissions
and number at most $j$, so the removed set $Z$ has size at most
$4(h+d)$. Put $R'=R-Z$. Every nonempty blocker family of a source
point on $R'$ now has a common point, since three pairwise
intersecting pairs without one form a triangle in its link.

Let $F$ consist of the free $r\in R'$, those safe individually with
$T$. For each $t\in T$ consider just the edges on $F$ making a
triangle with $t$. These form a star when nonempty. Fix an integer
$L\ge1$. Call the star large if it has more than $L$ edges and
in this case name its unique centre. Let $a$ count points named
by at least three different $t$. Use
$$
 f=h+|Z|+d,\qquad
 D(p)= (f+a)/p+4Cp+\sqrt{2dLC/p},\qquad 0<p\le1.                \tag{1}
$$

For any integer $b\ge1$ there is a partition into blocks with
fewer than $2b$ source points apiece. Assign disjoint entrant
sets from $R'$ of size at most the block size, so each assigned
point can individually enter $T$ on dropping that block. The total
number of vacant positions is at most
$$
                           C/b + D(p) .                           \tag{2}
$$
The same construction works for every $p$. No factor of $b$
multiplies the vacancies.

After equalizing the two options in each block by discarding one
original point per vacancy, the procedure in §3 produces $m$
vertex-disjoint witnesses. For every integer $H\ge1$ we obtain
components of at most $H$ blocks apiece whose two states have
equal size, with **every simultaneous choice safe**. Their common
deficit is at most
$$
       d+C/b+D(p)+10bm+4bC/(H+1).                                \tag{3}
$$
No payment in the reverse direction or between new rows is assumed.

## 2. Merging and the vacancy bound

Use the following triggers for a set of source points.

* For a nonfree entrant the set must hit every blocker on $T$.
* For a free entrant named once or twice it must contain a naming
  point. Ignore all other free entrants.

Start with singleton blocks. While two distinct blocks of size
less than $b$ trigger the same entrant, merge them and reserve that
entrant for the union. Freeze a block on reaching size $b$.

The reservation is permanent. In the nonfree case **one fixed
blocker** of the entrant meets both children, hence lies entirely
in the union. No disjoint set can trigger that entrant. In the
free case both naming points are already inside. Thus earlier
reservations cannot be reused by another merge and each block of
size $j$ carries $j-1$ distinct reservations, still triggered
there. Each merger also connects its children by an actual path
of length two via its entrant. The source points and reservations
of each final block therefore contain a spanning tree of such
paths.

Keep the reservations in frozen blocks. Each costs one vacancy,
giving the first term of (2). On the smaller final blocks the
trigger lists are pairwise disjoint by termination, and miss every
frozen reservation. Use up to the full capacity of each small block
from its list, retaining its reservations. Let the deficient small
blocks have total size $w$ and $l$ vacancies. Their combined lists
have size $w-l$.

Sample each deficient block independently with probability $p$,
and write $D$ for the union. Complete $T-D$ with a largest
compatible $A\subseteq R$. We have $|A|\ge |D|-h$. The expected
number of entrants with a sampled trigger is at most $p(w-l)$
by disjointness. Among nonfree points without a sampled trigger
we expect at most $4Cp^2$ entrants. Indeed fix a blocker on $T$
for each. Each of at most two sampling blocks meeting it that
does not trigger the point misses some fixed further blocker.
Hitting both requires one of at most four specified pairs of
distinct sampled blocks.

Here is the additional estimate for free entrants. Remove from
$A\cap F$ all points with sampled triggers and all $a$ exceptional
centres, if present. On the remaining set of size $z$, join two
points when they form a triangle with some member of $T$. Each
such tip belongs to $D$ by completion. Its star must be small
since any large star lost its centre. There are at most $L|D|$
edges. An independent set can accompany **all** of $T$, so has
size at most $d$. The random-order independent set bound gives
$$
 z^2\le d(z+2L|D|),\qquad
 \mathbb E z\le d+\sqrt{2dLpw}.
$$
This includes $d=0$. Comparing the lower and upper counts for $A$
now gives
$$
 pw\le h+|Z|+p(w-l)+4Cp^2+a+d+\sqrt{2dLpw}.
$$
Cancel $pw$ and use $w\le C$ to prove (2). In particular a free
entrant may occur at arbitrarily many small stars without costing
a repeated trigger in the merge procedure.

## 3. Paying only for real conflicts between blocks

Each deficient block has exactly one vacancy. Drop one arbitrary
source point from its original state. Ignore empty blocks. For each
block $B$ collect all recipient pairs in **other** blocks forming
a triangle with a retained original of $B$. Both pair ends must be
assigned outside $B$, possibly in the same other block. These
are the only remaining conflicts to check. A conflict with one
entrant lost a point of each blocker on switching its own block.
Both pure shores were safe to start with.

While a list contains two disjoint pairs, record those triangles
and remove the owner's block and all blocks containing the four
ends, recomputing the lists. This costs at most five blocks per
step. The two tips are distinct by cleaning. Join them by the
tree of §2 in the owner's block. The connecting path has at most
$2(|B|-1)$ edges, using the size before equalization. A dropped
source point may be on this original path. The path misses the
four pair ends since all reservations were retained in their own
blocks. Thus each record is two vertex-disjoint triangles joined
by a path and the $m$ records are vertex-disjoint even including
their paths. For example singletons cannot give a record.

Every remaining nonempty list has a common point since the
recipient shore is triangle-free. Draw one arc from its owner
to the block of that point. Switching every block of a weak
component together is safe. A surviving mixed conflict would
need an original and an entrant in the same component in opposite
states. As in [ExchangeBlocks §2](ExchangeBlocks.md), a graph
with outdegree at most one can be split into components of at
most $H$ vertices by deleting at most $2C/(H+1)$ blocks. Break
one cycle per oversized component, then cut off deepest subtrees
of size greater than $H$, charging each cut to disjoint sets of
at least $H+1$ blocks. Deletion only removes options and any list
whose common point disappears becomes empty. The size bound on
blocks proves (3).

## 4. Scale and Ramsey consequences

If $d+h=o(C)$, $a=o(C)$ and $dL=o(C)$ then (1) is $o(C)$ for
$p$ tending to zero sufficiently slowly. Thus (2) gives an
almost full assignment with slowly growing blocks. The extra
condition to get independent components by (3) is $bm=o(C)$
with $H/b$ tending to infinity. In particular, if there are
no triangles with one source and two recipient points then
$a=m=0$ automatically. This includes arbitrary bare contacts
and triangles of the other orientation.

For an explicit alternative assume $h+d=O(C^{1-\epsilon})$,
$0<\epsilon<1$, and put $\delta=\epsilon/6$. Take
$L=b=\lceil C^\delta\rceil$, $H=b^2$, $p=C^{-\delta}$.
Then one of the following holds.

* More than $C^{1-2\delta}$ distinct free centres each have
  three source tips, each giving over $C^\delta$ free leaves.
  The three tips are independent since they see a free centre.
  Tip triples for different centres are disjoint by uniqueness.
  Leaf sets may overlap.
* More than $C^{1-2\delta}$ disjoint connected records of §3 occur.
* There is a product of switches of deficit $O(C^{1-\delta})$
  with at most $2bH$ positions per component.

The first alternative is also Ramsey-priced. The graph on $F$
whose edges have tips in $T$ is triangle-free of independence at
most $d$, hence $a\le |F|\le M(d)$. Thus it disappears whenever
$M(d)\le C^{1-2\delta}$, including an exact source. At a least
failure the usual deficit bound after deleting $R$ alone need
not imply this inequality.

In the product case at least-failure order, take $q,k$ with
$q2^k\log C=o(C^\delta)$. By [ExchangeBlocks §3](ExchangeBlocks.md)
one common exclusion of $o(n)$ outsiders prevents every group
of at most $q$ from forcing a profitable return by specifying
at most $k$ component bits. The [record packing](RecordSplits.md)
can be made after that exclusion. This conclusion uses the actual
rows from the constructed partition.

[Checks](trigger_merges.py) exercise the merge invariants, completion
counts and simultaneous choices. These bounds do not show that either
physical obstruction is impossible at Ramsey order, or that the
product alone gives a cap-preserving order gain.
