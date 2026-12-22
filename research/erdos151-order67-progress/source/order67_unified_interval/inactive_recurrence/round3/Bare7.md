# Seven exterior vertices when A contains one bare edge

Under the assumptions of [Restore67](Restore67.md), allow exactly one
ambient bare edge inside A. **Every safe exterior seven still costs at
least 15 contacts into A.** In particular the triangle-free comparison
on the highs with at most two contacts has independence number at most
six and order at most 22 by R(3,7)=23. This does not assert distinct
endpoints at cost 15.

Suppose the cost is at most 14. By the one-edge argument in Restore67,
both endpoints of the bare edge belong to the initially missed set F.
Thus |F| is 11 or 12 by the one-edge cap-six bound of
[Caps](../../pure_neighbourhoods/five/Caps.md). Apply the same restoration
tests as in Restore67 with the bare edge prescribed in F. A mask must
now avoid containing both ends of this edge, and only safe subsets of
F enter the tests.

| Order | Maximum size of an independent private group | Maximum total of seven independent groups |
|---:|---:|---:|
|12|2|8|
|11|3|13|

At order 12 there are at least twelve private positions. They all see
their labels by bare edges since a marked one could move into F, giving
order 13 at cap six. This contradicts the first row. At order 11 there
are exactly fourteen private positions. If a marked one exists, move
it into F. A second move is impossible. As in Restore67 the thirteen
remaining positions are independent within each label group. This too
contradicts the first row. In the remaining case the fourteen positions
are bare private contacts, contradicting the second row. In particular,
the seven independent private pairs in the all-two case are impossible.

## Generating the bases

Run the following in this directory with assertions enabled.

```bash
g++ -O3 -std=c++17 Bare7.cpp -o /tmp/bare7
/tmp/bare7 | diff -u Bare7.txt -
```

The checker [Bare7.cpp](Bare7.cpp) uses the saturation generator from
Caps.cpp. For completeness, in a true base call the lower-degree
endpoint of the bare edge b, the other a. Delete b and complete the
remaining graph to a K₄-saturated graph without increasing its
triangle-free cap, which is at most six since the bare edge is gone.
Reverse this operation for every such parent.

Choose a and the set X of neighbours of b other than a. Every degree
in the base is at most six since each neighbourhood is safe. Therefore
|X|≤5. The parent has at least |X| neighbours of a outside X by the
choice of endpoint and the prohibition of triangles on a bare edge.
Insert b and remove all edges from a to X. Branch on removing one edge
of any triangle in X until X is triangle-free. This retains at least
one path to the desired base since every such triangle has an edge
absent in the true base. During this step reject any graph with a
triangle-free seven avoiding either endpoint. Further deletions
cannot repair this violation.

The resulting K₄-free graphs are then weakened by all sequences of
single-edge deletions preserving the bare edge and safe cap. Each
new safe seven must contain both ends of the deleted edge and omit
at least one end of the bare edge. Every valid base occurs since any
remaining extra edges can be removed in any order on the path to it.
Duplicate pruning requires an explicit isomorphism preserving the
bare pair setwise. Both orientations of the pair permit all the same
further weakenings. There are eight bases of order 12 and 8,899 bases
of order 11.

## Testing the groups

As in Restore67, no two members of a group can miss a common safe six,
no three a common safe five, and no four a common safe four. At order
12 no triple survives, and two distinct groups of size two are
impossible. At order 11 there are 59 candidate triples across all
bases, and no candidate group of four. To test a total of at least
fourteen, discard singleton groups and shrink some others if needed
until the sum of group sizes minus the number of retained groups is
seven. Thus enumerate j triples and 7−2j pairs for 0≤j≤3.

The per-position count from Restore67 starts at the base degree and
adds max(0,h−1) when h members of a group see that position. Indeed
all h can be included in a neighbourhood at the cost of dropping just
one label. The sum is at most six. The degree and total mask budgets
are unchanged. Pair compatibility is imposed on every two ordinary
pairs, and on every ordinary pair against every two members of each
triple. Compatibility between different triples is relaxed. Repeated
rows are allowed. [Bare7.txt](Bare7.txt) records visits indexed by
remaining pairs, including zero completed choices for both orders.

## Two internal bare edges

Under the same hypotheses with B=2, **every safe exterior seven costs at least 14**. Here is the additional test in [Bare7.cpp](Bare7.cpp).

If the missed set F contains both bare pairs, choose an endpoint of one outside the other pair. Deleting it gives a one-bare base. To restore it try every safe neighbourhood of size at most six in that base. Its vertices currently have degree below six. Choose the bare mate among the isolated vertices of that neighbourhood. Each safe six in the parent must contain the mate or an edge of the neighbourhood, or it could extend by the restored vertex. Thus every possible F is included, even when the two bare edges share an endpoint. No extension occurs at order thirteen, and there are 4,916 visits at order twelve. With fewer bare pairs the earlier order bound twelve applies. Orders above thirteen are impossible by restriction.

At a two-bare base of order twelve test masks avoiding both forbidden pairs. Count only safe subsets of the base. The same group search rules out four in one group and six units beyond the first in seven groups, so at most twelve members can be kept. For this invocation the target is six. The counts in Bare7.txt combine this search with the one-bare search on eleven vertices. The latter has target seven. The combined prefix counts do not give separate tests at shorter targets.

A cost at most thirteen leaves at least twelve positions missed, hence exactly twelve, with thirteen private positions. There is no possible move, so all thirteen see their labels by bare edges. If both internal bare edges lie in F the new test applies immediately. Otherwise discard at most two private positions to remove all bare edges outside F. The one-bare base at order twelve allows only eight members and the zero-bare base allows only seven by [Restore67](Restore67.md). Both contradict the eleven or more retained. This proves the floor. It also gives cost at least seventeen on eight labels, since dropping a largest label from cost at most sixteen forces every label to cost at most two, contrary to [EightThree](../closure43/EightThree.md).
