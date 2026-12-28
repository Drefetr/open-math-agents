# Why the bare neighbour and nonadjacent insertions both matter

Even with only four triangles in the host, **every successful
one-edge repair may have to delete an edge at the bare neighbour
and insert two nonadjacent vertices**. In the first example below
this holds on both prescribed signs. A second example with the
same parameters shows that deleting an edge at the bare neighbour
can be impossible even if one allows arbitrary new neighbourhoods.

Neither example obstructs the full choice of repairs. In particular
the second example already admits a fixed repair. Both are colourable
and no live deletion or Ramsey extremality is assumed.

## Setup and finite certificates

Use $N=26$, $C=8$, $v=25$, $p=24$, $W=\{0,1,2,3\}$ with shores
$R=\{0,1\}$, $B=\{2,3\}$. Join $v$ to $p$ and $W$. Colour the
spokes into $R$ and the matching $03,12$ red. Colour the spokes
into $B$ and the matching $02,13$ blue. The other neighbours of
$p$ are the seven independent guards $E=\{17,\ldots,23\}$.
Below are all remaining edges by their smaller endpoint.

| Vertex | Example 1 | Example 2 |
| ---: | --- | --- |
| 0 | 4, 7, 11, 16, 17 | 6, 7, 17 |
| 1 | 8, 14, 16, 18 | 8, 13, 18 |
| 2 | 5, 9, 12, 19 | 11, 15, 19, 21 |
| 3 | 6, 10, 12, 20, 23 | 9, 14, 20 |
| 4 | 8, 10, 18, 20, 23 | 13, 16, 20, 21 |
| 5 | 6, 7, 17, 20, 23 | 11, 12, 19, 20, 23 |
| 6 | 13, 14, 18, 19 | 10, 13, 18, 19, 21, 22 |
| 7 | 18, 22 | 8, 9, 11, 13, 18, 20 |
| 8 | 9, 17, 19 | 16, 17, 21, 22 |
| 9 | 18, 20, 21, 23 | 10, 19, 21, 22, 23 |
| 10 | 19, 21 | 11, 17, 20 |
| 11 | 14, 15, 18, 19, 20 | 14, 22 |
| 12 | 17, 18, 21, 22 | 17, 18, 21, 22 |
| 13 | 15, 17, 20 | 17, 23 |
| 14 | 17, 22 | 15, 19, 21 |
| 15 | 23 | 20, 22, 23 |
| 16 | 19, 20, 21, 22, 23 | 18, 23 |

In each graph the complete triangle list is $vrs$, $r\in R$,
$s\in B$. This certifies K₄-freeness, every bare edge and the
signing. To check safety, start with the empty set. Visit the
vertices in order, retaining every current set and also adjoining
the vertex to each set missing all its earlier bare neighbours.
Discard sets containing $v$ and meeting both shores. The remaining
families have respectively 17,659 and 18,550 sets, with maximum
size eight in each. This includes $E\cup\{v\}$.

For one sign write $K=H-v$. The exterior is $P=\{4,\ldots,23\}$.
Permitted deletions are exactly the edges at $W$ or $p$ in $K$.
A new neighbourhood must be independent after the edit and must hit
every independent eight-set there. Call it a star. Two adjacent
insertions require disjoint stars. Two nonadjacent insertions require
their union to meet every independent seven-set. These conditions
are sufficient by considering the number of new vertices in a
triangle or independent set, as in the [pair test](../Alternating/Pair.md).

## Example 1 forces the type of edit

Each side has twenty edges at $W$. On each sign the following nine
deletions leave an independent nine-set in the old graph.

$$
 (0,7), (0,11), (0,16), (1,14), (1,16),
 (2,9), (2,12), (3,10), (3,12).
$$

For each other deletion at $W$ and for the unchanged graph, enumerate
all independent sets missing $p$ by the same adjoining procedure,
now using the edges of the respective side after the edit. Form
their union as a family of labelled sets. Test this one family
against the eight-sets of the **unedited** side.

| Sign | Original independent eight-sets | Distinct candidates omitting $p$ | Hitting all tests |
| --- | ---: | ---: | ---: |
| Red | 84 | 11,980 | 0 |
| Blue | 80 | 12,058 | 0 |

All original tests survive every deletion. Deleting at $p$ adds
no candidate omitting $p$. Hence every star for every legal edit
in either side contains $p$, ruling out adjacent insertion.
For a deletion at $W$ or no deletion, both stars also miss all of
$E$, ruling out nonadjacent insertion.

For a deletion $pq$, the only new guard that can appear in either
star is $q$. The pair test gives exactly the following successful
choices, using nonadjacent vertices.

| Sign | Successful $q$ |
| --- | --- |
| Red | 17, 18, 19, 20, 21, 23 |
| Blue | 17, 18, 19, 20, 21, 22, 23 |

For example delete $p\,17$ and use the following neighbourhoods on
both signs.
$$
 \{p,0,1\},\qquad \{p,2,3,4,7,11,16,17\}.
$$
The second uses the whole exterior row of vertex 0. The replay
also builds and checks both resulting graphs of order 27.

## Example 2 forces retention of every edge at $p$

Put $Y=K-N_K[p]$, the graph on $0,\ldots,16$.
For each $q\in E$ on each sign, there is an independent seven-set
in $Y$ missing the neighbours of $q$. Adding $p,q$ after deleting
$pq$ gives nine independent vertices. This rules out all fourteen
choices. Yet even without an edit, adjacent insertions with
neighbourhoods $\{0,1,4\}$ and $\{2,3,12\}$ work on both signs.

The two examples separate the alternatives. A proof using only
edits at $p$ will have to use an extra hypothesis such as failure
of fixed repair. A proof limited to edges at $W$, or limited to
adjacent insertions, already fails under that extra hypothesis.

Run `python3 -B RamseyRelative/Rewire/bare.py` from the repository
root. The [replay](bare.py) uses Python 3.10 or later and the standard
library. The witnesses were found by heuristic search. The finite
checks are exhaustive and use no assumptions about the search.
