# A separate exterior calculation through six selected vertices

Let C be any 27 vertices in the order-67 host at H=38 with internal marked minimum degree eight, at least 125 induced marked edges and at most two internal bare edges B. Take the inherited comparison F on the exterior of order 40. Indeed only two lows are available in this exterior, so its marked graph admits a good colouring by the individual witness floor. Keeping bare edges and one colour gives a triangle-free graph whose independent sets are safe. For each exterior vertex y, let k(y) count all its contacts into C, and put K=Σk(y). Then

    deg_F(y) ≤ 13−k(y),    K ≤ 101−2B.

An independent exterior five misses an inner set of safe cap eight. Deleting one endpoint per internal bare edge leaves at most 18 vertices by [Nineteen](../../pure_neighbourhoods/five/Nineteen.md). Thus every independent five costs at least seven. An independent exterior six misses a region of safe cap seven, hence at most 14 vertices by [TwoBare](../../active_contacts/round3/TwoBare.md). Every such six therefore costs at least 13.

For B=0 this last floor improves to 14. Indeed at 13 the six hit exactly 13 distinct positions, all privately. Any single marked hit could be moved into the missed region, giving 15 vertices of triangle-free cap seven, impossible by [Caps](../../pure_neighbourhoods/five/Caps.md). Thus all hits are bare. One label supplies at least three private positions. These are independent. The [SixRestore](../../active_contacts/round3/SixRestore.md) single-group triple test on a bare-free 14-set of cap seven has zero surviving triples. Only this local test is needed. Its hypotheses hold because replacing the label by any two or three members together with seven or six compatible vertices of the missed region would give a safe fourteen. Also, the neighbourhood of a missed position inside the region and triple can be adjoined to the other five labels. In particular a degree-seven position there cannot lie in two masks. No order-25 degree budget or simultaneous four-pair test is used.

## Arithmetic

[Six.cpp](Six.cpp) gives K≥101 using the five and six floors 7 and 13. It gives K≥102 using 7 and 14. Respectively these exclude B≥1 and B=0. This uses only the following part of the [weighted recursion](../../active_contacts/round3/Weighted.md).

For a proposed K≤L write a,b,c,d for the counts of contacts 0,1,2,3. Then

    K ≥ 160−4a−3b−2c−d.

Keep only max(0,160−4a−3b−2c−L) threes and all vertices of the first three classes, omitting those of cost at least four entirely. The population p is an induced subgraph missing a fixed independent prefix of size s and cost w, initially zero. Recursion stops at s=6. Every prefix must meet its applicable floor. If an initial segment of the classes through cost i contains at least R(3,t−s) positions for t=5 or 6 greater than s, then w+i(t−s) must reach the t-floor. Upper bounds 1,3,6,9,14,20 suffice by elementary Ramsey recursion. For nine, a vertex of degree at least four or at most two gives the result immediately by its neighbourhood or six nonneighbours. Otherwise the degree sum would be odd.

At each occupied class i enumerate possible open neighbourhood count vectors. Their size is at most min(13−i,13−s) by the degree bound and independence with the prefix. Every cheapest sublist of neighbours together with the prefix must meet the applicable floor. After removing the root and its neighbours, the remainder must pass recursively with the root added to the prefix. Repeat the following support test to stability. Each class j used by a candidate vector must have a vector seeing i with componentwise sum at most p, since adjacent vertices have disjoint neighbourhoods. No actual vector is discarded by induction. Every occupied class must have a surviving vector.

Finally for each nontrivial subset of classes, count the crossing degree positively inside and negatively outside. Summing the minimum possible signed degree of each class times its size must give at most zero, since the actual sum vanishes. A survivor would only be necessary for realisation.

Compile with C++17 and optimisation. The two runs test 12,027 and 12,067 initial populations and permit none. These integer tests and the graph argument are outside Lean.
