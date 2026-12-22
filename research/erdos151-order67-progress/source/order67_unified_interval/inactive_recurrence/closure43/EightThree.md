# Extending the two-contact bound to three bare edges

**Theorem.** Suppose A has order 25 and each of its vertices lies on at least eight internal marked edges. Allow at most three internal ambient bare edges. Every safe eight outside A contains a vertex with at least three neighbours in A. In a triangle-free exterior comparison graph whose independent sets are safe, at most 27 positions can have at most two neighbours in A by R(3,8) = 28.

Use the enlarged unhit set Z and independent private pairs of EightBare.md. The order-25 argument there already excludes zero or one ambient bare edge inside Z when A has at most five. For b = 2 or 3 inside Z, no safe six exists in Z and its order n is at least nine. The present enumeration gives n ≤ 10. The independent private pairs available in that argument number at least

    8−2(n−9)−(3−b).

We test the weaker threshold 6−2(n−9) at b = 2 and the full 8−2(n−9) at b = 3. At b = 3 and n = 9 all eight pairs remain and their union is A outside Z. In that case each vertex of Z must end with degree within A at least eight plus its number of incident bare edges. Reject a partial selection already falling short even with two further neighbours per remaining pair. In all cases the degree cap is twelve by the elementary argument in RestoreOne.md.

## Additional enumeration

Use the same pair tests and maximum-degree ordering as EightBare.md. For each possible graph of bare edges start with its nonisolated positions, enumerating all additional edges among these positions. Exclude any choice producing a K₄ or a triangle containing a bare edge. With three bare edges their graph is a star K₁,₃, a path P₄, a path P₃ plus a disjoint edge, or three disjoint edges, respectively kinds 0 through 3. A triangle of bare edges is impossible. With two edges the graph is P₃ or two disjoint edges, respectively kinds 4 and 5.

After choosing the starting graph, successively add vertices of maximum degree among those outside the prescribed positions. The unhit graph has no safe six so safe sets are tracked through size five. At each new vertex its neighbourhood must be safe and its intersection with every earlier safe five must contain an edge. Any isomorphism pruning verifies a full permutation preserving both adjacency and the bare relation.

Compile EightThree.cpp under C++17 with assertions enabled and compare stdout with EightThree.txt. No graph reaches order eleven. All required prefix counts vanish. The additional enumeration uses only the two-contact hypothesis, the ambient K₄ and safe-set bounds, and the internal marked-degree floor.
