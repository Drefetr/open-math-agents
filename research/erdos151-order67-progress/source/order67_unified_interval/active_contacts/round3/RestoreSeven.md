# Restoring seven exterior vertices

Suppose G is the order-67 host with no safe fourteen. The set A has 25 vertices, minimum induced degree eight, B ≤ 1 ambient bare edges inside A and induced degree excess e+2B ≤ 30. By [RestoreOne](../../inactive_recurrence/closure43/RestoreOne.md) the internal maximum degree is at most twelve. No purity or critical excess assumption is used here.

**Every safe seven outside A has at least 15 contacts into A. When B=0, equality requires fifteen distinct positions reached by bare edges.** Thus at most 22 exterior vertices can have at most two contacts each if the exterior admits a comparison graph as in [Coverage](../../inactive_recurrence/Coverage.md). Otherwise the triangle-free comparison has an independent seven by R(3,7) ≤ 23 as used in [Weight](../../pure_neighbourhoods/five/Weight.md).

For a safe exterior set of t ≥ 7 vertices this gives at least 3t−6 contacts. Its seven cheapest cost at least 15 and all further vertices cost at least three. When B=0 at equality all contacts are bare and distinct. For t > 7 all costs are then at most three, with no more than six costs below three. Every two labels occur together in a minimum eight by adding all cheaper labels and filling with threes, so apply RestoreOne to that eight.

## Proof

Call the members of the safe seven Y labels. Let w count contacts into A, z count positions in A missed, P count positions private to a single label. Then P ≥ 2(25−z)−w. Select a maximum independent subset of each label's private marked neighbours, m vertices in total. Add these to the missed positions to form a set Z of order n=z+m. Every safe subset there joins Y safely. This remains true after removing any labels and restoring their remaining private positions to Z, using just the undeleted labels. Indeed a moved position has a single marked contact with Y, and the simultaneous moves at each label are independent. Thus Z has safe cap six. Write b for its internal bare count. By [Caps](../../pure_neighbourhoods/five/Caps.md), n ≤ 12 even with one bare edge.

Use an independent group of private positions outside Z at each label. From these groups discard at most B−b positions in total, one endpoint of each bare edge incident with a group, so no such bare edge remains. The following upper bounds hold on the total retained.

| n | b | Maximum group | Maximum total |
|---:|---:|---:|---:|
| 12 | 0 | 1 | 7 |
| 12 | 1 | 2 | 11 |
| 11 | 0 | 2 | 12 |
| 11 | 1 | 3 | 13 |

If w≤14 then z≥11. At n=12 we have m≤1. If m=0 then P≥12, all bare. For m=1 at most two of the P≥14 private positions are marked, since their common label has a triangle-free neighbourhood and independence one among the marked privates. Thus at least twelve bare positions are available before discards in either case, contradicting the table. At n=11 all fourteen contacts are private and bare. Both b cases fail again.

For B=0, w=15 we have z≥10. At n=12, for m=0,1,2 the respective lower bounds on P are 11,13,15, with at most 0,2,5 private marked positions. The last bound uses R(3,3)=6 inside a label neighbourhood or at most two at each of two labels. More than seven bare positions remain. At n=11 we have m≤1. All remaining private positions are independent within each label. Indeed bare contacts see no other member of their group. For m=1 all remaining marked ones have the moved vertex's label and are adjacent to the moved vertex. Hence they are independent by four-clique exclusion. Now P−m ≥ 13 contradicts the table. So z=n=10 and m=0 as required.

The same table applies to an arbitrary 24-subset of A with no internal bare edge, retaining the degree and excess budgets from A. Every safe seven outside A costs at least fourteen into this subset. Otherwise z≥11, and at n=11 all thirteen contacts are private and bare. At n=12 there are at least eleven private bare positions before any discards by the same argument.

## Exact test

Compile and run with assertions enabled.

    g++ -std=c++17 -O3 RestoreSeven.cpp -o /tmp/restore-seven
    /tmp/restore-seven

The verifier imports the saturation and explicit isomorphism checks of Caps.cpp. At orders ten through twelve generate all saturated graphs of triangle-free cap six and all spanning subgraphs retaining the cap by successive edge deletion. After deleting an edge, any newly triangle-free seven must contain both endpoints. Once a deletion fails, further deletions cannot repair it. The saturated class counts are 25, 17 and 1. The full counts are 9,133, 403 and 8.

For b=1 remove one endpoint of the bare edge to obtain a graph just generated. To restore it try every triangle-free neighbourhood of size at most six among vertices of degree below six. Its bare neighbour is isolated in that neighbourhood. Any triangle-free six not meeting that neighbourhood in an edge must contain the bare neighbour. Otherwise adding the new vertex would give a safe seven.

A group member has a safe neighbourhood mask in Z. A subset of Z is missed if its intersection with the mask is independent. Enumerate unordered mask pairs with repetition. No safe six can be missed by both, since restoring the pair after deleting its label would yield fourteen. No degree-six vertex of Z can be in both masks. Its six neighbours in Z and both restored vertices would form a safe subset of its neighbourhood and could join the six retained labels. Test each triple passing all pair tests against every safe five, and every quadruple whose first and last three masks passed against all safe fours. None of the latter survive.

| n | b | Bases visited | Pairs | Triples |
|---:|---:|---:|---:|---:|
| 11 | 0 | 403 | 47,739 | 0 |
| 11 | 1 | 21,066 | 4,466,738 | 125 |
| 12 | 0 | 8 | 0 | 0 |
| 12 | 1 | 8 | 32 | 0 |

At two distinct labels restore subgroups of sizes i,j ≥ 2 alongside a safe (9−i−j)-set missed by all their masks. There must be a triangle, necessarily an edge between groups with a common neighbour in this set. A possible edge requires independent mask intersection by four-clique exclusion. Thus the union of all such eligible intersections must meet every commonly missed set of this size. This is a necessary test only.

Give each nonempty group gain its size minus one. To violate a total bound L the gain must be at least L+1−7. By discarding positions we may select exactly that gain, using only pairs and triples. Enumerate multisets of groups at this target with the preceding two-label checks. Charge all mask occurrences to degrees in A, capped at twelve for each vertex of Z. Their total budget is 8n+30−2|E(G[Z])| since every vertex of A outside Z has degree at least eight. When only pairs are used, first discard any candidate too costly even alongside the cheapest possible others. Search in nondecreasing cost so each next cost lower bounds all subsequent ones. When a triple is used, put all triples first. All targets end with zero selections. The graph arguments and enumeration are outside Lean.

## Two bare edges

If B=2, with the same degree conditions and e+2B ≤ 30, every safe exterior seven has **at least fourteen contacts**. Here we keep the order-25 degree bound from RestoreOne, whose local proof uses the internal degree floor without requiring a small bare count.

The same verifier extends each one-bare base once more. Require the new neighbourhood to avoid containing both ends of the earlier bare edge, and test every safe six of the previous base as before. This generates every required two-bare graph up to labelling, since even when the two bare edges meet, one can delete a vertex incident with exactly one of them. There are zero extensions to order thirteen. With fewer bare edges order thirteen was already impossible. Thus again n≤12.

If w≤13 then z=n=12 and all thirteen contacts are private and bare. When b=0, discarding two members leaves eleven, over the cap of seven. When b=1, discarding one leaves twelve, over the cap of eleven. At b=2 the verifier visits 12,170 bases, with 46,290 candidate pairs and zero triples. The same search with gain six ends at zero selections. This excludes thirteen private members across seven groups.
