# A shorter proof for the clean layer e=28 at 42 highs

Use the [restoration result](../../inactive_recurrence/closure43/README.md).
At H=42 and e=28, A has order 25 with no internal bare edge, and all
42 exterior vertices are pure. Their contact counts q into A belong to
one of the 20 [histograms](../../inactive_recurrence/closure43/top_counts.csv).
A direct argument removes every row.

Take C to be the induced graph of those with q≤2. It is triangle-free.
It has no independent eight by [EightBare](../../inactive_recurrence/closure43/EightBare.md).
Its maximum degree is therefore seven. An independent five, six or seven
must hit at least 7, 11 or 13 active vertices respectively, by
[Caps](../five/Caps.md) and [Nineteen](../five/Nineteen.md). These are
the weaker floors, sufficient here.

**A zero.** If q(x)=0 then the set Z of nonneighbours of x in C outside x
contains no independent five. Hence |Z|≤13 by R(3,5)≤14 and |C|≤21.
The only row with a zero meeting that bound has counts (1,6,14,21,0)
at costs zero through four. Thus |Z|=13 and x has degree seven in C.
Those seven neighbours are independent, so at most one costs one.
In Z there are at least five ones. Pick two nonadjacent ones.
They have degree at most four inside Z, leaving at least three other
vertices of Z missing both. Two of these are nonadjacent. With x
this gives an independent five costing at most six.

**No zero.** Give each member of C weight 3−q, hence one or two.
Every independent set has weight at most eight. This is immediate
through size four and follows for sizes five through seven by the
displayed contact floors. In each of the eight rows without zeros,
C weighs at least 29 and there are at least five vertices of weight two.

Choose nonadjacent weight-two vertices x,y. Delete x and its neighbourhood
at cost at most ten, then y and its remaining neighbours at cost at most
eight since those neighbours are independent together with x.
At least 11 units remain. At most eight vertices remain, since nine
give an independent four, and these with x,y form a six costing at most
ten. Thus there are still at least three vertices of weight two.
Pick two nonadjacent ones z,w. Deleting z and its remaining neighbours
costs at most six since those neighbours are independent with x,y.
At least five units remain, including w. Every remaining independent set
has weight at most two by adjoining x,y,z. Thus w is universal there,
and its neighbours are independent with weight at most two. This gives
at most four units, a contradiction.

This argument is independent of the contact recurrence in [Contact](Contact.md).
It uses the published histograms and concerns only H=42, e=28.
