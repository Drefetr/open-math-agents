# Six crossings at original ID 389

Here $a=31,e=18,D=24$. Work after the normalization of [Three](Three.md)
and use the induced excess throughout. Layer gives $W\le1364$. The
positive thresholds fail by the same comparison as in Three, with a
new threshold-two price. At threshold zero split on the graph joining
two marked crossings in a triangle with an exterior chord, the type O
graph of [CrossCoverage](../../../order67_lower33/CrossCoverage.md).

## Bipartite type O graph

Apply the complementary assignment of CrossCoverage, including its
finite check for arbitrary active chord bits. The crossing bits on
every type O edge are opposite regardless of the exterior chord.
Consequently the constructions of [Three](Three.md) and
[Simultaneous](Simultaneous.md) apply unchanged with induced excess
18. In the singleton comparisons the assignments may vary after each
active deletion. The number of copies of every surviving crossing
remains one in the pair, so the weighted degrees used in the calculation
are fixed. The corrected price numerators for a triangle and for no
triangle on $I$ are respectively −102096822684626 and −15042996185132.

## Nonbipartite type O graph

There is a five-cycle of marked crossings with the same active endpoint
$x$. In fact the type O graph is triangle-free and at each active vertex
there are at most five marked crossings. The five exterior ends induce
a chordless cycle in the link. The active centre has $h=13,j=8,b=0$.
Its link independence number is at most six. Its eight active neighbours
contain a witnessing eight-link of independence number at most four
by [Upper32](../../../order67_lower33/Upper32.py), and the cycle
adds at most two. Completing the link cannot increase that number.

At most one other crossing exists. Thus each other active vertex has
at most one marked crossing, each exterior vertex has at most two,
and total degree slack on the active vertices is at most one. There
are at least five exterior vertices with $j>0$ and $q=h-j\ge2$.
These are exactly the extra restrictions used in [Cycle.py](Cycle.py).

Use the **unchanged** starter and covering extensions of Three, with
no postponements and no extra chord copies. Every exterior marked
edge is taken once over the three selections. In each selection take
the same cycle spokes in both comparisons.

* With no selected cycle chord take three spokes at a vertex cover.
* If all cycle chords are selected take no spokes.
* Otherwise choose a selected chord, take neither end spoke, and
  alternate along the other four chords. This takes two spokes.

Every cycle triangle has one or two selected edges. The three counts
of chosen spokes sum to at most seven. If only one selection meets
the cycle, it covers all five chords. If the extra crossing exists,
its only possible triangle meets a cycle spoke and an active chord.
Give that crossing the complementary bit to the active chord in each
comparison. If this triangle is removed use arbitrary complementary
bits. This works after **every** active deletion. In particular use
the restriction of the original cycle choices even if $x$ is deleted.

## Singleton prices

Apply the same paired slack argument as in Simultaneous. At $x$ in
a selection with $i$ chosen spokes the double and single counts become
$i,8$ and the counts into the active set remain unchanged. In particular
$18-(2i+8)\ge0=j-8$. For an exterior vertex with selected exterior
degree $t$, the ordinary counts are $b+t,j$ with $r,j$ into the
active set. At an actual cycle end with spoke bit $l$ they are
$b+t+l,j-1$ with $r+l,j-1$ into the active set. In the code, passing
$b+l,h-1$ to effective before adding $t$ still suppresses the reverse
contact improvement for a newly double-only vertex, since $h\ge3$ there.

The argument for a double-only vertex needs its positive-weight
neighbourhood independent. Any triangle with two double edges and a
positive third edge would survive in one comparison after deletion
of an active vertex outside the triangle, which is impossible.
Internal active marked edges all have weight one, so the charge
using $e+8r'$ applies with the new count $r'$ of double contacts.
The other active vertices have their old counts. The slack proof
therefore uses exactly the effective coefficients of Simultaneous.

At $x$ price the total chosen spokes positively. At cycle ends price
the chosen bits negatively at the same rate. These terms cancel.
Maximize locally over sorted exterior triples summing to $q$, allowing
every eligible exterior vertex either the ordinary case or any three
spoke bits. At $x$ enumerate sorted counts through three with sum at
most seven. This relaxation gives corrected numerator −12568508186689.
[Three.py](Three.py) checks [Cycle.json](Cycle.json) and reports the
larger of the cycle bound and the respective bipartite bound in each
of the two columns for threshold zero.
