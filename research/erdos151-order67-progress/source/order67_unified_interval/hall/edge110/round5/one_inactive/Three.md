# Three bare edges with mixed exterior vertices

**Transfer.** Assume the reduced completed order-67 hypotheses, $34\le H\le41$, $a=25$, $e=20$, $B=3$. No such graph exists. This applies to **every** refinement by exceptional types, $E,D,j,u$ and $X$, including a proper critical union. For a record with key $(H,a,E,D,e,j)$ intersect the $B=3$ refinement with mask zero. Retain the other refinements for their own tests. This lemma alone leaves a coarse record open if it could have another bare count.

Let $A$ be the active support and $Y$ its 42-vertex complement. The host is $K_4$-free with maximum degree thirteen and no safe fourteen. Keep all ambient labels. A safe set contains no triangle and no bare edge. Put $k(y)=|N(y)\cap A|$ counting both labels. The internal marked minimum degree on $A$ is at least eight. The internal degree sum including bare edges is 226, so $\sum_Y k=99-u$ for total ambient deficit $u$ on $A$.

## Choosing the comparison at three prescribed vertices

Every safe triple of $Y$ can be made independent in some triangle-free comparison on $Y$ whose independent sets are safe and whose degrees are at most $13-k$. We prove the stronger fact that the red colouring of all edges within the triple extends to a colouring of the inherited marked graph on $Y$ with no monochromatic triangle.

For the initial comparison a safe triple always exists. Take three neighbours of an exterior vertex within $Y$ if possible. Otherwise $Y$ has maximum degree at most two, so greedy selection gives an independent triple.

Freeze the triple. Remove all other highs in any order. Each has marked degree at most seven, since at least six of its incidences are bare. Continue removing vertices of current marked degree at most seven outside the frozen triple. If $r>0$ unremoved vertices outside it remain, all are inactive lows and $r\le42-H\le8$. If their degrees were all at least eight in the remaining marked graph, their subgraph alone would have minimum degree at least five. This forces a triangle, since adjacent vertices in a triangle-free graph have disjoint neighbourhoods. Its degree sum in the remaining graph is at most $2(r+3)\le22$ by $K_4$-freeness, contradicting $3\cdot8=24$.

Now colour the frozen triple red, which works by safety. Restore vertices in reverse order. The marked link among at most seven previously restored neighbours is triangle-free. It admits a bipartition with at most one edge uncut. To check this, pad with isolates to seven and for nonbipartite links fix an induced shortest odd cycle. A seven-cycle uses the whole graph. For a five-cycle the remaining two vertices have independent neighbourhoods in the cycle and may be adjacent only for disjoint neighbourhoods. [Three.py](Three.py) tests all these possibilities against bipartitions until one works. Colour the restored spokes by the two parts, swapping the colours if necessary to oppose the colour on the uncut edge. No monochromatic triangle is created.

Keep all bare edges and the blue marked edges on $Y$. Any triangle would be entirely blue. Any independent set avoids bare edges and cannot contain an all-red triangle. The prescribed triple is independent, and the degree bound follows from the ambient bound. Only the removal of the other highs uses the high marked-degree cap in this construction. The inactive lows have no marked-degree cap beyond their ambient bound. The comparison may be chosen after specifying the triple.

## Contact counts

Import the safe-set results [Five](../../round4/three_bare/Five.md), [PureSix](../../round4/three_bare/PureSix.md), [Seven](../../round4/three_bare/Seven.md) and [Eight](../../round4/three_bare/Eight.md), including the corrected suffix test in Eight. The internal degree and neighbour bounds they require follow from [Local](../../../../critical_transfer/round3/Local.md) on the spanning support, as in [Transfer](../../../../critical_transfer/round4/Transfer.md). These restoration tests use safe exterior labels, the induced active degrees and the inherited edge types. They do not assume all exterior vertices high. The floors at sizes five through eight are $5,11,14,17$. At cost at most twelve a safe six must reach at least eleven distinct actives. The equality description of a safe eight at cost seventeen also supplies the large-set condition in Five.

Run the [two profile passes](../../round4/three_bare/Profiles.py) using [Weighted](../../../../active_contacts/round3/Weighted.md). We use only its comparison tests. For the first pass the complete list through clipped total 99 consists of the following counts at weights $0,1,2,3,\ge4$ in order.

$$
(0,z,27-2z,15+z,0),\qquad z\in\{0,7,8,9,10\}.
$$

In particular $u=0$. An independent five of cost five would consist of ones. All other 37 vertices must see it since any additional vertex would give a six costing at most eight. At least $74-60=14$ have a unique neighbour in the five since its degree sum is at most $5(13-1)$. Two with the same unique neighbour are nonadjacent by triangle-freeness and would form an independent six of cost at most ten with the other four ones. This raises the independent five floor to six in every comparison. The second pass leaves only $z=0$.

## Counting the cheap contacts

Call the 27 vertices of weight two cheap. If an active vertex sees three cheap vertices, they form a safe triple because they lie in a neighbourhood. Use the comparison chosen for this triple. Each root has at most seven cheap neighbours, since eight would be independent and cost only sixteen. Of these at most five can be adjacent to that root alone among the three, since the other two roots could join six such neighbours. Thus the cheap neighbourhood union has size at most $(3\cdot7+3\cdot5)/2=18$. At least six further cheap vertices avoid all three roots, and they contain an independent three by $R(3,3)\le6$. The resulting safe six costs twelve but reaches at most $1+3+2\cdot3=10$ distinct actives, a contradiction.

Hence each active has capacity two for cheap contacts, although the demand is $2\cdot27>2\cdot25$. The argument uses the same placement of every exceptional low throughout. No comparison needs to make all such triples independent simultaneously.

## Verification

From `order67_unified_interval` run

```sh
python3 -B hall/edge110/round5/one_inactive/Three.py
```

The checker pins the imported statements and profile program from `96ac27ea986b23e75eeb0a1afb66978af37bc26c`. The program in turn pins the weighted C++ source, built in a temporary directory. Expected counts are 203 link cases, five then one profile, demand 54 and capacity 50. This checks the new finite calculations and imports the previous safe-set enumerations as stated in the [three-bare proof](../../round4/three_bare/README.md). The deduction is conditional on those computer-assisted results and the historical graph inputs. There is no new Lean verification.
