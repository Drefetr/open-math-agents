# Order 67 with 44 highs

This is a partial computer-assisted reduction from the published 7ff10d26d06d9df58900d720768c423692dfdd03 result, under its unchanged hypotheses. G is K₄-free on 67 vertices with no safe fourteen-set and no good colouring of its marked graph. Use the definitions, criticality inputs and prior exclusions in [the previous proof](../order67_exchange45/Order67Exclude45.md). In particular any minimal core Q has minimum active degree eight, total excess at least eight and at least 22 active vertices. A high has at least six bare neighbours and hence at most seven marked neighbours.

## The 22-active case is impossible

Use the active set L itself as the inner class. Let Y be its complement, including the single inactive low z. The marked graph on Y is colourable. Otherwise a minimal obstruction there has minimum active degree eight, but only z could have that many marked neighbours. Thus the graph F on Y consisting of the ambient bare edges there and one colour of the marked edges is triangle-free and every independent set is safe.

This is the only property of the outer class needed besides its cardinality. Here are the details of the transfer.

* Overlap bounds ambient degrees **within L** by ten, since each such neighbourhood is a triangle-free enlargement of the core link. All are at least eight. Count outer contacts at u in L as the number of high neighbours plus the indicator of adjacency to z. This total is at most 13−d(u) ≤ 5.
* At each root use its ambient L-neighbourhood S. Count z once among unreached, private, marked single or multiple contacts according to its actual ambient edges to S. It contributes exactly its number of contacts to walks. Private groups are independent since their anchor edges are bare. Marked singles at an anchor induce a triangle-free graph on at most five vertices. Selecting maximum independent subsets and adjoining the unreached vertices gives W of order 45−q. For any anchors I, an F-independent set in W and the corresponding private groups extends S minus I safely. Thus the same private-group tables and the same marked-single correction apply, including the penalty for anchors with five marked singles.
* The corrected coverage bound 7k+4 applies also to z with k neighbours in L. For k≥3 use 22, for k≤1 use 10k. For k=2 adjacent contacts both are marked, giving at most (3·22+20)/5. For nonadjacent contacts the union has size at most 18 by overlap at any degree-ten endpoint, or by summing two degrees at most nine.
* Consequently the minima 59,71,80 and walk minimum 41 at a ten in the [exchange proof](../order67_exchange45/README.md) hold verbatim. The aggregate inequality in Order67Rank22.excess_cap gives B≤22. At a core ten the two inner neighbourhoods agree, so 41≤w≤50−s gives s≤9. There is no need to relax either bound.

All subsequent ten-pivot tests use Q alone. The exact cover and simultaneous-pivot replay gave the same four arbitrary codes and zero survivors for f=6 through 11 (1, 4, 46, 1142, 88634, 33827 graphs). For maximum degree nine, link extension, diamond, rank and the order-22 overlap bound are intrinsic. The small-degree deletion uses only Q, as do the K₃,₃,₃ exclusion, row widths, exchange masks and packing at vertex zero. A fresh replay on the published eleven-position list gave 66924 exchange or degree exclusions, 9 tripartite, 67 ordinary overloads and 67 packing exclusions. The enlargement, extremal census and completion of §§3–5 of the previous proof depend only on those intrinsic conditions. We invoke the existing census and completion results, without repeating the billion-graph scan. This rules out 22 active vertices even when the outer class contains z.

## The order-23 rank bound

For maximum degree nine, let a,b count eights and nines, c count cross edges and T₈,T₉ be the respective sums of link edges. The two-endpoint extension and diamond marking checks from caps.py are independent of order. They give edge codegree at most four, at most three for two eights, and T₈≤8a+c. As before T₈+T₉≥3m by the triangle-edge null-vector argument. For a nine v with link size in edges t and s neighbouring nines, the number of edges on its thirteen nonneighbours is 20+b/2+t−s. Summing over nines gives

    2E = 22b + b² + 2T₉ + 2c ≥ 41b + b² + 184.

Hence a maximising nine has at least 35 residual edges since 4(b²−27b+184)=(2b−27)²+7. Order67Rank23.lean verifies the arithmetic implications only. This bound does not apply to arbitrary nines.
