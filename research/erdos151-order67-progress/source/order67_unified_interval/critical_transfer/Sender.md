# Order 24 requires a vertex of degree ten

**Theorem.** In the transferred order-24 case neither (6,18,0) nor (4,20,0) is possible. The entries count degrees eight, nine and ten in the minimal core Q.

The proof uses only Q. Besides criticality, K₄-freeness and the two populations, it needs the following facts for maximum degree nine.

* Each link is triangle-free, has minimum degree two and has at least two uncut edges in every bipartition. No edge has more than four common neighbours. These are the earlier criticality and two-endpoint extension tests.
* Every eleven-set contains a triangle by checkpoint 13Census.
* At every nine v the fourteen nonneighbours R excluding v span at most 42 edges by checkpoint 31Sixteen. In fact the bound at eighteen nines is 41. For M edges, t edges in the link and h nines there, the residual has M−72+t−h edges by degree counting. Checkpoint 31Sixteen gives t−h ≤ 8.

The new local calculation uses no inherited lists and runs with Python alone. The proof is outside Lean.

## Precolouring the link

The graph Q is connected. Otherwise one component alone is noncolourable, contrary to minimality. Thus there is a nine v adjacent to an eight u. Let S be the nine-position link at v.

**Finite lemma.** There is a set X of three or four vertices of S avoiding u with all the following properties.

1. The graph on S minus X is connected.
2. The sum over X of eight minus the degree in S is at most 21.
3. Some edge colouring of Q[X] has the property that every completion to the edges of S permits the spokes from v to be coloured with no monochromatic triangle at v.

Here S is used both for the positions and their induced graph. The enumeration in sender.py generates the links in nondecreasing degree order. Try all degree lists with entries two through four and even sum. At each row i, choose its later neighbours to complete its degree. They require spare degree and must share no earlier neighbour with i. After the row, a later position can gain at most the number of other later positions. Among consecutive positions of the same target degree with identical earlier columns choose an initial segment. Indeed the labelling with lexicographically greatest upper triangular word in row order satisfies this restriction, since interchanging two such positions does not change earlier rows. Test all bipartitions up to complementation. The 511 retained labelled graphs can include isomorphic copies.

For each graph with t edges, use one bit per edge colouring, indexed by the t colour bits. Each of 512 spoke assignments permits every colouring except those giving some edge the same colour as both spokes. Take the union of these sets of permitted colourings. Enumerate the candidate X satisfying the first two properties. For each colouring on X test whether the nonempty set of completions is contained in this union. Check every possible u. Running `python3 -B sender.py` gives the following output.

    Nine-links by edge count [(10, 9), (11, 120), (12, 234), (13, 78), (14, 48), (15, 19), (16, 3)]
    Nine-link positions by size of X [(3, 4152), (4, 447)]

## Deleting the unprescribed positions

Fix such a colouring on X. It cannot extend to a good colouring of Q minus v, since then the lemma would colour Q. Choose a smallest vertex set containing X in Q minus v on which the extension fails. Write this set as X ∪ W and let O be its complement in Q. The set W is nonempty since X is triangle-free.

Every w in W has at least eight neighbours in X ∪ W. Otherwise delete w and extend the prescribed colouring there by minimality. The standard critical link extension at degree at most seven restores w without touching the prescription. Indeed a triangle-free graph on at most seven vertices has a cut leaving at most one uncut edge. Colour the two classes of spokes oppositely, placing any uncut edge opposite its own colour.

Hence every w in W has at most one neighbour in O. The eight u lies in O because it already lost v. Any vertex of S minus X adjacent to an omitted member of S has also lost v and must likewise be omitted. Connectedness gives W ⊆ R. Each x in X has at most eight minus its link degree neighbours in R, since it sees v. Thus e(W,X) ≤ 21.

Put n = |W|. If n = 14 the degree sum at W would require 112 ≤ 2·42 + 21. If n = 13 it would require 104 ≤ 2·41 + 21. For the latter, each vertex of R has a neighbour there, since otherwise its neighbourhood is contained in that of v and a good colouring after deleting it extends by copying v. This proves n ≤ 12. Also each vertex in W sees at least four others in W. Two adjacent vertices there have at least eight neighbours each in X ∪ W and at most four common neighbours, so n + |X| ≥ 12 and n ≥ 8.

## Using the eleven-set bound

We use two elementary facts. Every K₄-free graph on five vertices has a triangle-free four-set. An independent triple can be joined by any fourth vertex. Otherwise the complement is triangle-free with independence number at most three. It contains two disjoint edges since a triangle-free family of pairwise intersecting edges is a star, leaving four independent vertices. Those two edges give two independent pairs in the original graph.

Every K₄-free graph on eight vertices has a triangle-free five-set. An independent triple can be joined by two nonadjacent remaining vertices. A degree at least five suffices by taking neighbours. Otherwise the complement is triangle-free, has maximum degree three by the four-clique exclusion and minimum degree three by the degree bound. It has no independent four, so cannot be bipartite. A shortest odd cycle is induced. It cannot have length seven since all seven vertices would need the sole remaining vertex as neighbour. Thus it is a five-cycle, which is also triangle-free in the original graph.

For x in W write A for its neighbours in W and d for their number. Call a vertex of O bad if it sees both ends of an edge in A. At most floor(d/2) are bad because no member of W sees two members of O. Any triangle-free subset of the other vertices of O can be joined to A without a triangle. Indeed two members of O cannot have a common neighbour in W.

Since |O| ≥ 8, degrees d = 7, 8, 9 would leave at least 5, 4, 4 good positions respectively. These contain triangle-free subsets of sizes 4, 3, 2 respectively, giving a forbidden eleven-set. Thus d ≤ 6 throughout W. Now 2n ≤ e(W,X) ≤ 21 gives n ≤ 10. At n ≤ 9 we have |O| ≥ 11. Degree six then leaves eight good positions containing a triangle-free five-set. Thus d ≤ 5, forcing 3n ≤ 21, contrary to n ≥ 8.

At n = 10 there are at least nine vertices with d = 6 since 80 ≤ Σ d + 21. At each such x there must be three bad positions in O, otherwise the at least ten positions of O include eight good ones. Thus the six neighbours in W are partitioned into three adjacent pairs, each pair sharing one neighbour in O.

Take such a pair y,z at x and let o be its common neighbour in O. If y has degree six in W, the same partition at y pairs z with some other neighbour t of y. Since z already sees o and no other member of O, t sees o. But then o,y,z,t form a K₄. Hence every neighbour of x in W has degree at most five there. This contradicts the fact that at most one vertex does. The two maximum-nine populations are excluded.
