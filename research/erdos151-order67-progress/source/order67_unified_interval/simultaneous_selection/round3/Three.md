# Original order 67 with three inactive lows

Work in the original noncolourable branch with 33 highs. Here
$a=31$ and the inactive set $I$ has three vertices. Write $e,D$
for the original $e_0,D_0$. The [integer replay](Three.py) checks
and excludes all thirteen open triples of [Original5](../transition/Original5.csv)
with $a=31$ and $e=20,22$, plus both $a=31,e=18$ triples with $D=24,25$. Each strict exclusion applies to **every** signing
route at its original triple. No successor or normalized width, degree
or defect is identified with the original one.

## Imported setup

Use [Layer](../transition/Layer.md), [Normal](../transition/Normal.md),
[Two](../transition/Two.md) and their project inputs. Normalize at
highs as in Normal, also allowing the extra move of Two at a high with
exactly three marked neighbours, two in $I$ and one high, if the two
inactive neighbours are nonadjacent. In that move give the high spoke a
plus and the other two a minus. The removed triangles have at most one
low each, and only a high-high edge becomes bare. Thus all the same
invariants persist for any three-element $I$. Iterate both moves to
stability, then complete only among highs. Use the resulting host
throughout the proof. Each numerical width bound is applied to that
host at its unchanged triple.

At a vertex write $h=d-b$ for its marked degree, $j$ for marked
degree to the active set and $s$ for marked degree to $I$. At a
high put $q=h-j$. There are at most $D-e$ marked crossings.
The positive starter thresholds of Layer fail by the Normal prices
evaluated on these columns, with new threshold-two prices at
$e=D=20$ and $e=18,D=24$. At $e=D=20$ the active degree sum forces full
active saturation and zero marked crossings. All other new prices below are
used only at threshold zero. Thus at most six highs have $q\ge4$.

At $D-e$ from five through seven the unchanged threshold-zero price
with $W\le1362$ already excludes IDs 390 and 399–401, without any
modification below. ID 389 uses [Cycle](Cycle.md). For the ten
remaining triples $D-e\le4$.

## Changing the starting triple

Begin on $I$ and all highs with $q\ge4$, using the four-colour
construction from [Lower32](../../../order67_lower33/Order67Lower32/Order67Lower32.md).
These at most nine vertices have three selections. Every marked edge
appears once overall, and every triangle has exactly one selected edge
in each copy.

* If $I$ is a triangle, each copy contains a different one of its
  three chords. Choose one of the two cyclic orders uniformly and add
  the next chord to each copy. This adds three selected edges, costing
  348 score units. Each chord is now missing in a different copy,
  equally likely to be either of its original two missing copies.
* Otherwise add every missing copy of every marked chord in $I$.
  This costs at most 464 since at most two chords occur.

No starter triangle becomes fully selected. Two new edges of a single
triangle would require it to lie inside $I$, where that does not happen.
Every starter edge remains covered. Postpone only the highs listed below.
For all ordinary remaining highs, insert in any order using the covering
extension through three. Thus these insertions add no surplus. For the
unchanged selections there is also a separate plain Layer score.

## Last insertions

For a high with $q=s>0$, all exterior spokes end in $I$. If $I$
is not a triangle, select none. All exterior triangles at the high
already have their chord selected. This saves $q$ copies. For a
triangle on $I$, at most two of its vertices can neighbour a high.
At $q=1$ select nothing, and at $q=2$ select one spoke in the
unique copy missing its chord. In both cases save one copy.

Now consider $x$ with $h=3,j=0,s=2$. Its two inactive neighbours
$u,v$ must be adjacent by the extra normalization. The third marked
neighbour $y$ is a high meeting exactly one of them, say $u$.
This follows since $xy$ needs a triangle and the graph has no
four-clique. The only triangles through $x$ are $xuv,xuy$.

If $y$ is another postponed high it must be of the same type, on a
different chord through $u$. These pairs are disjoint. In the
nontriangle case take just $xy$ in all three copies. In the triangle
case choose $xu$ when the first chord is missing, $yu$ when the
second is missing and $xy$ in the remaining copy. In either case
three of the five edges' worth of copies suffice, saving two in total.

Otherwise $yu$ has been covered. In the nontriangle case take only
$xy$, in precisely the copies missing $yu$, saving at least one.
In the triangle case take $xu$ in the copy missing $uv$ and $xy$
in copies missing both $xu$ and $yu$. This uses at most three copies.
If $y$ was a starter high the location of its original $yu$ copy
is fixed before the cyclic order is chosen. With probability at least
one half this copy differs from the copy missing $uv$, in which case
at most two copies suffice. The expected saving is at least one half.
An ordinary nonstarter $y$ here has $q\le3,s>0,j>0$. Indeed
$j=0$ would force at least two marked low neighbours by Normal, making
it another postponed page. There are at most $q-s$ such incidences
per exceptional $y$. Charge back half a unit on each, allowing all
of them zero saving. The same random choice is used everywhere.
Linearity of expectation suffices.

These are total savings, so even when two postponed highs are adjacent
one can count their joint five edges once, in either insertion order.
By formula (4) of Lower32 each unit saved lowers the score by at least
102. The penalties at high vertices can only increase when edges
selected later meet them. These arguments explain all modified score
terms, including the factors 51.

## Crossing bits

At most four marked crossings need no coverage condition on exterior
chords. Their triangle-free conflict graph is bipartite, so in each
comparison pair use complementary parts. This covers every mixed triangle.

For $e=20$ and $D\le24$ use the additional independent
[simultaneous comparison](Simultaneous.md) with these same original
parameters. No common optimizer for the two tests is required.

## Replay

Run `python3 -B Three.py` in this directory with assertions and g++
available. This rebuilds the original Layer and Normal columns and the
new prices, verifies the strict signs and checks [Three.csv](Three.csv).
The output lists original IDs, all three positive thresholds and the
two threshold-zero alternatives. Where the plain test suffices both
last columns contain the same value. The largest corrected numerator
among the fifteen exclusions is −4,316,451,535 at scale 100,000,000.
No optimization library is required for verification.

For the new rows the old coefficients are affine in $s$. Restore
intermediate integral $s$ columns between each pair of retained endpoints
before imposing the tighter tests. A triangle on $I$ forces $s=2$ at each
inactive low. An outsider has at most two neighbours there and if it has
a bare neighbour there it has no second neighbour there. Without that
triangle the sum of $s$ on the inactive vertices is at most four.
These restrictions concern the normalized host. The proof depends on
the imported graph and computational results of the transition directory.
It makes no claim of a full formalization or an exclusion of all 33-high
origins.
