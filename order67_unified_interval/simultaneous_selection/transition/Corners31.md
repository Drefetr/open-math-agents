# Exact triangle count at order 31 and excess 16

A minimal witness with these parameters has **exactly 133 triangles**.
By [MaxNine31.md](MaxNine31.md) it has fifteen eights and sixteen nines.
Its 132 edges give at least 133 triangles by [Strict25.md](Strict25.md).
Suppose there are at least 134. In the mixed-price accounting of
[No14.md](No14.md) total slack is at most 512−312=200. In particular
every marking has slack between zero and 200.

## Corner types

At each end of a triangle record the two incident edges with the
following information. A bit 0 means degree eight and 1 means degree
nine. An edge label is (p,j), its codegree and the number of common
nines. Codegree is at most four. This is known at a light endpoint.
For two nines, five common neighbours are impossible by the two-end
test of TenPrice.md. The replay repeats this test at codegree five
over the 61 nine-links. Greater codegrees cannot occur in those links.

A corner centred at a vertex with bit a, having other endpoints x,y,
gets the record

    (a, (bit(x),label(vx)), (bit(y),label(vy)), F, H).

Usually F and H are empty. When the triangle has at least two eights
and both incident edges have codegree three, F records the possible
projected families of spoke strings in the order x,y and H in the
order y,x. Identify both orders of the corner by taking the
lexicographically smaller record after reversing the two positions
and interchanging F,H.

Specifically, for F remove x and y from the link at v. For each
colouring of the remaining link enumerate every legal assignment
to the remaining spokes. Retain their restriction to the two other
common neighbours of vx followed by the two of vy. This is a set
of four-bit strings. Use both orders within each pair independently.
Record each nonempty set by a mask whose bit i represents string i,
in the order used by TenPrice.py. Keep only inclusion-minimal sets,
listing their masks in increasing order. Thus an actual family has
a retained subset. This is exactly the triangle test of TenPrice.md
with a specified link at every corner.

## Prices and replay

The final entry in each row of Corners31.json is the signed price
of the preceding record. Unlisted records cost zero. Run
`python3 -B Corners31.py` with GCC and assertions enabled. Starting
from TenPrice.py, enumerate the eight- and nine-links and their
heavy markings within the slack budget, applying the triangle,
pair and endpoint tests. The following two integer checks suffice.

* At every eight, −30240 plus its sum of corner prices is at most
  4896 times its slack. At every nine replace −30240 by 89856.
* The three prices on a triangle total at least zero. Match corner
  records in all orders with matching vertex bits and edge labels.
  For every triple with negative total, all three projected families
  are present. With the vertices in order v,x,y use the groups on
  vx,xy,vy. Pick one retained mask at each vertex on the groups
  in the respective orders (vx,vy), (vx,xy), (xy,vy). In each
  case the triangle test finds one spoke string in each of the
  masks allowing the three triangle edges to be coloured.

For the last check, if a negative triple occurred then delete a
triangle edge and take a good colouring. Freeze the edges outside
the three stars. Actual projected families are nonempty by this
colouring. Choose consistent orders on the three common groups,
then choose retained subsets. The strings guaranteed by the check
lift independently since they use distinct stars to the fixed
outside positions. The triangle can now be restored with both
colours while respecting all outside common neighbours, a
contradiction.

Summing over the population gives slack at least
(−30240·15+89856·16)/4896=201. This contradicts the budget 200.
