# A cheap six at one internal bare edge

Use the order-67 assumptions, with 25 active positions A and a pure exterior. Assume internal marked minimum degree at least eight, 110 induced marked edges and one internal bare edge. **Every independent exterior six with all six contact counts at most two has all six counts equal to two.** No assumption on the shortfall, on X or on which marked edges lie in critical witnesses is needed.

## Reduction to five pairs

Write F for the subgraph on positions of A missed by the six, retaining all ambient labels. It has safe cap seven, since any safe eight extends by the six. By [TwoBare](../../../../active_contacts/round3/TwoBare.md), F has order at most fourteen. If the six had at most eleven contacts, they would have exactly eleven, reaching eleven distinct positions. Five of the six labels would have two private positions each and one would have one. Each private pair is independent by the bare spokes.

If F misses an endpoint of the unique bare edge, remove one private position incident to this edge. At least four private pairs remain, with no bare edge in F or among or to those pairs. The four-pair calculation of [SixRestore](../../../../active_contacts/round3/SixRestore.md) gives a lower bound 143 on the degree sum over F, counting its internal edges twice and the selected mask sizes once. That calculation requires only the bare-free region consisting of F and the four pairs and their restoration by dropping their labels. Here the degree sum on F inside A is at most
`222 − 11·8 = 134`.
This leaves the case where F contains the bare edge.

## Enumeration with the bare edge in F

Every neighbourhood inside F is safe, hence has size at most seven. To reconstruct F delete one bare endpoint y, leaving its mate x in a bare-free 13-set of triangle-free cap seven. Complete this set to a maximal K₄-free graph. The generator from [Caps](../../../../pure_neighbourhoods/five/Caps.md) covers all such completions. Use the single-extension stage of TwoBare, included here through the construction of the candidate rows. Try all choices of x and of the other neighbours S of y, at most six. Every triangle-free seven avoiding x in the completion must meet S in an edge to avoid extending by y. Delete edges between x and S, since the bare pair has no common neighbour. If S still spans a triangle, branch on its three possible edge deletions. Some branch keeps every true edge, by K₄-freeness. Throughout, both projections deleting one bare endpoint must retain triangle-free cap seven. A newly triangle-free eight after deleting an edge must contain its two endpoints.

Restore the bare edge. Recursively delete every other edge in turn whenever both projections retain their caps. This includes deletions incident to y. All true subgraphs are covered by monotonicity. Isomorphism pruning compares the graphs after adjoining a marker adjacent precisely to x and y. Each match requires an explicit bijection fixing the marker. The graph passed to the restoration test has the marker removed and maximum degree at most seven. Degree rejection does not prevent further edge deletions.

## Pair search

A private position has a mask given by its neighbours in F. The mask is safe. A safe set in F is open to this mask if its intersection with it is independent. In that case the private position can join the set after dropping its label. No safe seven can be open to both masks in a private pair, as restoring two positions alongside seven and five labels would give fourteen. To accelerate this test the verifier computes sets of open sevens as bit vectors. It checks that every inclusion-maximal safe mask containing an edge has at least one open seven. This also holds for all its subsets, so an independent mask, open on every seven, cannot participate. If no nonindependent mask exists then all of F would be safe except for its bare edge, impossible. Every possible pair of masks extends to a pair of maximal masks passing the same open-seven test. The preliminary filtering by these maximal masks uses only this test.

For two different private pairs, a safe six open to all four masks would yield fourteen positions with the four members and four retained labels. A triangle is required. It must use a cross edge and a common neighbour on the six, since the two pairs induce a bipartite graph. A cross edge requires independent mask intersection, by K₄-freeness. The union of such eligible intersections must therefore meet the six.

At each vertex v in F the number of pairs whose two masks contain v plus its degree in F is at most seven. Take its neighbours in F and its neighbours among all private pairs, retaining the six labels except for those contributing a neighbour. These positions are safe and each doubly used pair contributes one net position. The degree in A of v is at most twelve by [Local](../../../../critical_transfer/round3/Local.md). It is at least eight plus its internal bare degree and at least its degree in F plus all selected mask occurrences. The sum of these lower bounds, taking the maximum at each vertex, is at most 134.

The verifier tries pairs in nondecreasing order of cost, the sum of the two mask sizes, with repetitions allowed. The degree sum in F plus the total cost of five pairs must fit 134. The cheapest pair bounds the cost of any remaining pair. In ordered search the current cost also bounds each later cost. No multiset of five survives. This finite check and its graph argument are outside Lean.

## Replay

Run in this directory with assertions enabled. The imported four-pair check can also be replayed separately.

```sh
g++ -O3 -std=c++17 ../../../../active_contacts/round3/SixRestore.cpp -o /tmp/order67-six-restore
/tmp/order67-six-restore
g++ -O3 -std=c++17 Six.cpp -o /tmp/order67-six-pure
/tmp/order67-six-pure
```

The first run gives minimum 143 over 318 four-pair prefixes. The second gives the following exact counts. Prefix length zero counts bases passing the initial five-pair cost check.

```text
cores 1316 single rows 16304 graph classes 70343
bases 70343 pairs 1880541 prefixes 4126 27079 15 0 0 0
```
