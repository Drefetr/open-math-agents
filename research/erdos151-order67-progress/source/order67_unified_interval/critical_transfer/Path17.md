# A prescribed pair of adjacent edges through order 17

**Lemma.** In a K₄-free graph on at most 17 vertices the two edges of any induced path a–b–c can both receive red in a good edge colouring.

If this fails choose a smallest induced counterexample retaining a,b,c. Each remaining vertex has degree at least eight, by the degree-seven spoke extension used in Sender.md. Some remaining vertex w sees an endpoint, say a. Indeed if neither endpoint has such a neighbour they are pendant and we may use the same construction below at any remaining vertex, ignoring both pendants, then colour both edges red. There has to be a remaining vertex since the path alone is colourable.

Let S be the neighbours of w and R all other vertices except w. Then S is triangle-free and |R|≤8. We will use the following small enumeration. On any K₄-free R of size at most eight one may give each vertex zero or one adjacent head, making chosen edges red and all others blue, satisfying both conditions below.

* Every triangle uses both colours.
* For a blue edge with both heads defined, its endpoints and their heads together contain a triangle.

One may require **either** any one vertex to have no head **or** any specified arc along an edge to be chosen. Pad smaller graphs by isolates. Run the standalone checker with assertions enabled.

    g++ -O3 -std=c++17 path17.cpp -o /tmp/path17
    /tmp/path17

It checks 568,242 labellings with head 0 undefined and 245,407 with arc 0 to 1 required. There are no failures. The checker places each vertex with every earlier adjacency mask not creating a four-clique. Fix labels 0,1. In a labelling maximising the sequence of earlier masks lexicographically, the mask of any later vertex i restricted to positions below j cannot exceed j's mask for 2 ≤ j < i. Swapping i,j would then improve the sequence. This justifies the only symmetry pruning. The search tries every allowed head choice until one works and reconstructs both graphs for each trial.

Colour the spokes from w red and S blue. A cross edge xs, with x in R, is blue exactly if the head of x sees s. Two blue cross edges from x to adjacent vertices of S would make a K₄. A red edge of R is chosen at one end, which therefore cannot send a red cross edge to a common neighbour. A blue edge of R cannot have two blue cross edges to the same vertex, by the second condition and K₄-freeness. This gives a good colouring.

If a,b,c all lie in S, both edges are blue. If a,c lie in S and b in R, leave b headless to make both red. If only a lies in S choose b pointing to c. The edge bc is then red and ab red since c misses a. Finally suppose a,b lie in S and c in R. If b,c have a common neighbour in R point c there, making both prescribed edges blue. Otherwise leave c headless and change bc to blue manually. There is no common neighbour in R, and every other edge from c to S is red, so this creates no blue triangle. Exchange colours globally whenever needed. This proves the lemma.

## Consequence for a ten

Let v be a ten with link S and thirteen remaining positions. Suppose some induced path X of three vertices in S has the property that every colouring of S with both path edges red allows extending the spokes of v. Delete v. Repeatedly discard a vertex outside X with fewer than eight remaining neighbours, keeping X. There must still be **at least eighteen vertices**. Otherwise the lemma colours the remainder with the chosen prescription. Restore the discarded vertices in reverse order by the degree-seven spoke extension. Then extend the spokes at v, a contradiction.

In particular one can test the link alone. Initially discard the eights of S outside X. Among the remaining positions of S outside X discard each nine with one discarded link neighbour, and each ten with at least two. Iterate to stability. At least two positions outside X must survive because the thirteen original nonneighbours and X account for at most sixteen positions. This is a necessary condition and a new filter for the ten branch.
