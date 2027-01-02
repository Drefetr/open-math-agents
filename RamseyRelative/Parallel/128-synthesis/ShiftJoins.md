# A mixed join with unbounded link chromatic number

There is a uniform one-rank reduction for two nonbipartite
links with **no fixed chromatic bound on one side**. It
works even if every pair of opposite link edges must be
forbidden together. It uses both bare contacts and triangles.
On odd cycles there is a parity reason why the triangles alone
cannot do the job.

## 1. Order theorem

Write $S_d(n)$ for the shift graph on increasing $d$-tuples
from $[n]$. Each increasing $(d+1)$-tuple joins its first
and last windows of length $d$. Put $r=8n+1$, $n\ge5$.

In a four-clique-free graph $G$ of safe cap $c$, open two
distinct vertices $p,q$ and delete any further set $Y$.
Safety excludes bare edges and triangles. Write $H$ for the
remainder and $A,B$ for the surviving neighbourhoods of $p,q$.
Assume distance at least three between $A,B$ in $H$. Suppose
there are graph homomorphisms
$$
              H[A]\to C_r,\qquad H[B]\to S_4(n).                 \tag{1}
$$
Isolates need no map. The roles may be reversed.

**Then adding contacts between the links gives a graph of
order $|G|-2-|Y|$ and intrinsic safe cap at most $c-1$.**
In particular in any graph of maximum order $L(C)$ at the
least failing cap, with $M$ the triangle-free Ramsey order,
$$
                 |Y|\ge b=L(C)-M(C-1)-2.                       \tag{2}
$$
This uses smaller-cap comparison directly, with no secondary
extremal objective. If (1) holds after a preliminary deletion
$Z$ even before separation, then the remaining maximum number
of internally disjoint $p,q$ paths of lengths two through four
is at least $b-|Z|$. Indeed delete the minimum short-path cut
of [ReturnJoins §2](ReturnJoins.md). The maps restrict.

The links in (1) go beyond the two standard colour tests.
For $d\ge2$ the shift graph is triangle-free. Orient towards
increasing windows. In a triangle the least window would have
two out-neighbours with identical initial $(d-1)$-tuple,
which cannot be adjacent. If $S_d(n)$ is $k$-colourable,
colour a $(d-1)$-tuple by the set of colours of its extensions
to the right. For consecutive shorter windows the colour of
their joint $d$-tuple belongs only to the first set. Thus
$\chi(S_{d-1}(n))\le2^k$. Since $S_1(n)=K_n$, already
$S_4(n)$ has unbounded chromatic number. The other side
can be the odd cycle itself or any graph mapping to it.

## 2. A local rule

Use a matrix on the nonisolated parts of the links. A zero
means no contact, a one requires a bare contact and a two
installs a contact allowed to have tips. Require every
two-by-two rectangle on opposite edges to obey these rules.

* A one has zeros at its two side neighbours in the rectangle.
* With no one, the rectangle has three twos or exactly two
  twos sharing a side.

Thus a one really is bare, since each link vertex in this
part has an incident edge and there is no external common
neighbour. A rectangle with no one has a triangle and
no rectangle is full. Join each isolate to the entire
opposite link. A pair of isolates gives a bare contact,
and an isolate against an edge gives a triangle.

All triangles using a new contact use two contacts and a
link edge, by separation. Those link edges were already
supported in $G$. There is no four-clique, since the links
are triangle-free and a crossing four-clique would fill a
rectangle. Therefore every output-safe set was safe in $G$.
If neither pivot can return, the set includes a blocker on
each side, either an originally bare neighbour singleton
or a link edge. A bare neighbour is isolated in its link.
The rules forbid every such pair of blockers. Returning
one pivot proves the cap claim. This proof also applies to
any pullback along the two homomorphisms, because adjacent
vertices map to adjacent vertices.

## 3. The eight transitions

Build rows on $S_4(n)$, one per cyclic position of $C_r$.
At threshold $t$ write $k$ for the number of entries of a
window strictly below $t$. The even row gives 2 for $k\le3$
and 0 otherwise. The odd row gives 2 for $k\ge3$ and 0
otherwise.

Start at the even row for $t=1$. In eight steps advance to
the even row for $t+1$. Windows **not** containing $t$
alternate the stated even and odd rows, starting even.
For windows containing $t$ use column $h$ of the following
table, where $h$ is the position of $t$ from 1 to 4.
Columns 0 and 5 display the outside boundary values.

| step | 0 | 1 | 2 | 3 | 4 | 5 |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 2 | 2 | 2 | 2 | 2 | 0 |
| 1 | 0 | 2 | 0 | 0 | 2 | 2 |
| 2 | 2 | 2 | 0 | 1 | 0 | 0 |
| 3 | 0 | 0 | 1 | 0 | 2 | 2 |
| 4 | 2 | 2 | 0 | 0 | 2 | 0 |
| 5 | 0 | 2 | 2 | 2 | 2 | 2 |
| 6 | 2 | 2 | 0 | 2 | 0 | 0 |
| 7 | 0 | 2 | 0 | 2 | 2 | 2 |
| 8 | 2 | 2 | 2 | 2 | 0 | 0 |

At step zero $k=h-1$ on these windows. At the next
threshold the count is $h$, giving exactly step eight.
For consecutive windows containing $t$ their positions are
consecutive. Losing $t$ from position 1 leaves a window
entirely above $t$, column 0. Gaining it at position 4
follows a window entirely below $t$, column 5. Thus all
rectangles touching a changing window occur as consecutive
rows and columns in the displayed table. Each of these
forty squares satisfies §2 by inspection. The two ones have
only zero side neighbours.

For an edge with neither window containing $t$, the counts
are consecutive or equal at 0 or 4. The vertical pairs
(even, odd) at counts $0,1,2,3,4$ are respectively
$20,20,20,22,02$. Consecutive pairs and the two repeated
extremes satisfy the rule, also in reverse order.

After $n$ advances we have $8n+1$ rows including the first.
The last is all zero and the first all two. Their common
boundary satisfies the rule and closes the odd cycle.
This proves (1)–(2). The table is fixed independently of
the graph and cap.

## 4. Why both kinds of contacts matter

Suppose both links contain odd cycles and all opposite
edge pairs on those cycles must be blocked by crossing
triangles within their rectangles. This is impossible.
Use binary contact bits and read a row around the second
cycle. Give the row the parity of the number of consecutive
pairs of ones, counting the closing pair.

For two adjacent rows every rectangle has either three
contacts or two on one side. Modulo two, the number of
full horizontal sides plus the number of empty vertical
sides is **one** in each case. Sum around the second cycle.
Every empty vertical side is counted twice. Thus adjacent
row parities differ, impossible around the first odd cycle.

In particular if all opposite edge pairs must conflict and
the two internal edges retain support, **each product of odd
cycles needs a bare crossing contact**. Otherwise any
conflict in those four vertices would be a triangle as
above. A product of two families of vertex-disjoint odd
cycles needs at least the product of their sizes in distinct
bare contacts. This conclusion is for the full demand,
not an assumption on the maxima in [TraceJoins](TraceJoins.md).

Conversely if all crossings are bare, the neighbours on one
link of the two ends of any opposite edge are independent
sets whose union must hit every edge. Their complement is
independent too, giving a three-colouring. Thus for large
$n$ the full product on $C_r,S_4(n)$ requires both mechanisms.
One can preserve all internal supports by giving each link
a spare universal tip on its own side in addition to its
pivot, as in ReturnJoins.

## 5. Allowing short paths at the same price

For disjoint links one can use the same matrix without
separating every pair at distance two. Complete the two
links to the prescribed crossing pattern, requiring all
existing crossings to be included. On the proposed graph
check the following.

* Every originally bare surviving edge stays bare, and
  each one and each isolate-to-isolate contact stays bare.
* For every new edge, its common neighbourhood is independent.

These suffice. A new four-clique would violate the second
test. The first preserves original safety, and every demanded
triangle is present. Thus the same return proves (2).
For example, with no old crossings, a common exterior tip
on a two is allowed provided its two spokes were marked
and the common neighbourhood test passes. A common tip on
an unused cell costs nothing. One can make the checks after
a shared deletion, retaining the original bare exclusions.
If using an earlier matrix after deletion, restrict the old
isolate convention as well. Newly isolated vertices do not
require singleton tests unless originally bare at the pivot.

## 6. Shared deletion and multiple rank drops

In the same $G$ take $m$ disjoint pivot pairs. Remove all
$2m$ pivots and one common $Y$. Use (1) on the remaining
links of each pair. Require disjointness within each pair
of links. Links of different pairs may overlap. Install
the union of the prescribed contacts. It suffices to check
the two conditions in §5 on the final graph for all pairs
together. In fact extra edges in a zero cell can be allowed
under those checks. They cannot destroy a required triangle.

On the $m$ indices join two if any original edge runs
between their pivot pairs. Let $d$ be a lower bound on the
independence number of **every** graph obtained by picking
one pivot per index in $G$. The independence number of the
index graph itself always works for $d$, and $d=m$ for
pairs mutually anticomplete. For each output-safe selection
one pivot per pair can return individually by §2. Pick
$d$ independent points among these actual choices. They
return simultaneously since no forbidden clique can contain
two. Thus at first failure, for $1\le d\le C$,
$$
                  2m+|Y|\ge L(C)-M(C-d).
$$
The checks on tips cannot be made separately for different
pairs. A sufficient automatic case has the unions of the
two links for distinct pairs disjoint and anticomplete,
with the original separation inside each pair. Then all
new triangles are internal to single installations.

[Checks](shift_joins.py) verify the local identity, the
transition table, the lifted physical join and an instance
with a retained exterior common neighbour. No existence of
a sufficiently cheap mapped pair in a first failure has been
proved. In particular high chromatic number alone does not
supply a map to a shift graph.
