# A safe seven costs at least fourteen

Let A have 25 vertices of internal marked degree at least eight and total internal degree sum 226, with three bare edges. Assume the K₄-free host has no safe fourteen. Use the internal degree ceiling twelve in [Local](../../../../critical_transfer/round3/Local.md). All labels are ambient. The seven exterior vertices need only be safe.

Suppose their total contact count is at most thirteen. By [PureSix](PureSix.md), omitting a most expensive vertex leaves cost at least eleven. Thus every cost is at most two. The only possible pattern is one single and six twos, since omitting a two must leave at least eleven.

## The untouched region

The untouched set F has order at least twelve and safe cap six. A neighbourhood in F is safe, so each degree there is at most six. Write b for the number of bare edges in F. Use the order and group bounds of [TwoBare](../../../../critical_transfer/round3/TwoBare.md) for b at most two. The order is at most twelve in these cases. This bound also holds for b = 3 by the new enumeration below. A larger base could be restricted to thirteen positions retaining every bare edge.

Therefore all thirteen contacts are private, meaning each reached vertex sees just one of the seven labels. Every contact is bare. Otherwise adjoining the endpoint of a private marked contact to F would give a thirteen-set of safe cap six, since the single marked edge across the cut cannot obstruct safety. Group reached vertices by their label. Each group is independent by bareness. Discard one private endpoint per bare edge outside F. With b = 0,1,2 this leaves at least 10,11,12 members respectively. Those figures exceed the corresponding bounds of 7,10,10 in TwoBare. Its group tests concern just the retained subsystem, with internal degree ceiling twelve and excess budget at most thirty. Here the excess is 26. We are left with b = 3, six intact pairs and one singleton.

## Enumeration for three bare edges

[Seven.cpp](Seven.cpp) uses the saturated generator of [Caps](../../../../pure_neighbourhoods/five/Caps.md) at cap six. A graph with three bare edges on twelve or thirteen vertices can be obtained from a bare-free region on nine or ten. Indeed the bare graph is a forest since a triangle cannot contain a bare edge. Remove a leaf, then a leaf of the remaining edges, then a final endpoint. These operations preserve the safe cap.

1. Generate every saturated bare-free graph at each starting order. Repeatedly try each one-edge deletion, keeping graphs with no triangle-free seven. A newly triangle-free seven must use both endpoints. Every graph of interest has a saturated completion, and the cap holds all the way down to that graph. An isomorphic copy may be skipped since the earlier copy tried every edge.
2. Add one vertex and exactly one inherited bare edge three times. Choose its neighbourhood S among the vertices of degree below six. It has size at most six and must be safe. The bare mate must be isolated in S. Every old safe six whose intersection with S is independent must contain this mate, since otherwise the new vertex extends that six safely. Test all such mates. These conditions use no relabelling of edges that lose their triangle witnesses.
3. There are no extensions to order thirteen. At twelve, mark each bare pair with a separate auxiliary vertex joined to its endpoints for isomorphism testing only. Require a bijection preserving adjacency and keeping the set of auxiliary vertices invariant. The new and inherited isomorphism tests both check an explicit bijection. Hashes only select candidates.

## Restoring six pairs

Give each private vertex its neighbourhood mask in F. This is safe. A set is open to a mask if the intersection is independent. Since all bare edges lie in F, there is no bare edge to a restored vertex inside A.

* Two masks for one label cannot have a commonly open safe six. Restoring both with that six and the other six labels gives fourteen. Likewise neither pair can see the same degree-six vertex twice, as the pair and those six neighbours would lie in a neighbourhood.
* At two labels consider a safe five open to all four masks. Restoring the four positions with the five and five remaining labels requires a triangle. It must use a cross edge of the two pairs with a common neighbour in the five. A cross edge is possible only if its common neighbourhood in F is independent by K₄-freeness. Require the union of all such eligible intersections to meet every commonly open five.
* Count every retained mask entry against its base degree ceiling twelve. The total mask budget is at most 8·12 + 26 minus the degree sum in F by the minimum degree eight outside F. Enumerate multisets of pairs in nondecreasing cost, allowing repetition. A candidate anywhere in a six-pair solution must fit alongside five copies of the cheapest price. When t pairs remain the cost of the next choice times t is a lower bound. All compatible later candidates stay available regardless of price.

[Seven.txt](Seven.txt) records 315,284 visits to order twelve, 7,521 distinct bases and 54,883 eligible pairs. The prefix counts for zero through six chosen pairs are 4,315, 8,324, 2,276, 40, 0, 0, 0, starting only on bases with candidate pairs. This excludes the required six. The check uses integer arithmetic and is outside Lean.
