# Extending the monochromatic path test to order 18

In any K₄-free graph of order at most 18 **without a K₃,₃,₃ subgraph**, the two edges of any induced path abc can be given the same prescribed colour in a good colouring. The additional hypothesis holds throughout the order-24 investigation by checkpoint 08. In the peeling test of Path17, at least **nineteen vertices**, hence at least three other link positions at a ten, must survive.

Assume a smallest induced counterexample H containing abc. Each vertex outside abc has degree at least eight and a link admitting no cut with at most one uncut edge, by extending after deleting that vertex. There exists a neighbour w of a other than b that misses b. Otherwise the link at a is a star centred at b, possibly with no leaves. Colour H minus a well, copy bc onto ab and give the other spokes at a the opposite colour. A good colouring of H minus a exists by the previous order-17 lemma applied to any induced two-edge path, or by colouring disjoint cliques of order at most three directly when there is none.

Use the head construction of Path17 at w with neighbourhood S and remaining positions R. Then a lies in S and b lies in R. For at most eight positions Path17 gives the required choice. Suppose R has nine positions.

**Case c in R.** First try b pointing to c. On failure let A be the neighbours of a in R, a triangle-free mask containing b but missing c. Try c pointing to b with b headless, or b pointing to some neighbour other than c outside A. In either case ab and bc are red. If all successful targets for b in the latter test lie inside A, try b pointing into A and c pointing away from b. This makes both edges blue. The checker finds a choice for every required mask.

**Case c in S.** Try b headless, making both edges red. Otherwise collect all neighbours z for which the head test succeeds with b pointing to z. It suffices that one such z meets both a,c or neither. Otherwise these targets split into two classes each inducing an independent set, since b sees them all and a,b or c,b would complete a four-clique. Whenever this split is possible the checker finds a vertex u in R other than b missing b, with a K₃,₃ among its neighbours.

Such u has degree at least nine in H. Indeed in a triangle-free link on eight positions containing that bipartite graph, each additional vertex sees at most one side, so it can be placed opposite that side. At most one edge remains uncut, impossible. Change pivot to u. There are now at most eight remaining positions. If u sees an endpoint of the path, Path17 applies. Otherwise all three path vertices are among those positions. The second checker gives a conflict-free choice with both path edges red or both blue. This proves the claim, using global colour interchange whenever necessary.

## Checks

Compile with GCC, C++17 and assertions enabled.

    g++ -O3 -std=c++17 path18.cpp -o /tmp/order67p18 && /tmp/order67p18
    g++ -O3 -std=c++17 inside8.cpp -o /tmp/order67i8 && /tmp/order67i8

Both generate nondecreasing degree sequences and form successive upper-triangle rows, enforcing triangle-free common neighbourhoods at each edge. Among consecutive positions of equal prescribed degree and identical earlier columns take neighbours first. Interchanging positions shows that a lexicographically greatest upper-triangle word obeys this condition. Remaining degree tests count available later positions. The nine-position generator uses the Turán bound 27 and skips failures at equality, since equality forces K₃,₃,₃. Test all labels for the distinguished vertices, padding the smaller residuals by isolates when necessary.

Each successful search is verified directly by reconstructing red edges and checking all triangle colours and conflict conditions. Branching on uncovered triangles only serves to find positive witnesses. In the second checker first try both endpoints pointing to the middle, then forbid either path edge from being chosen. Its 22,691 labellings and 440,940 path tests give no failures.
