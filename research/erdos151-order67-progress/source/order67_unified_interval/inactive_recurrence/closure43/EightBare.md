# Eight exterior positions at orders 24 and 25

**Theorem.** Assume the order-67 host hypotheses. Take A of order 24 with maximum induced degree ten, or of order 25 with the ordinary degree bound thirteen. Assume at most one edge of G[A] is bare in the host. Every safe eight-set S outside A contains a vertex with at least three neighbours in A. Both marked and bare contacts count.

If the inherited marked graph outside A has a good colouring, at most 27 exterior vertices have at most two neighbours in A. Indeed the bare edges plus one colour form a triangle-free graph whose independent sets are safe. Apply the classical Ramsey bound R(3,8) = 28. At 42 highs and 25 active positions the exterior has 42 vertices. At 42 highs and 24 active positions it has 43, including the inactive low. Both permit this comparison by the critical order floor.

The same calculation gives a conditional extension at order 25 with up to five internal bare edges. For any putative S with at most two contacts per member, the set Z defined below **must contain at least two of the bare edges**.

## Enlarging the unhit set

Let a = |A| and suppose every member of S has at most two contacts in A. Start Z with the positions of A missed by S. A private pair consists of two distinct contacts of one owner in S, each missing the other seven owners. If a private pair is adjacent in G, the triangle through its owner makes both spokes marked. Move one of its two members to Z, separately for each such pair. Each moved vertex sees only its owner in S, and their owners are distinct. Thus no forbidden bare edge or triangle straddles S and Z. This remains true after removing any subset of owners of the remaining private pairs and placing their pairs on the Z side.

Write n = |Z|, so n ≥ a−16. Let b be the number of ambient bare edges inside Z, and B the number inside A. Work under b ≤ 1. At least

    8 − 2(n−(a−16)) − (B−b)

private independent pairs can be retained with no bare edge from a retained pair to Z or between retained pairs. To see this, count a missing incidence as spoiling one owner, and a position reached d ≥ 2 times as spoiling at most d ≤ 2(d−1) owners. Each move into Z removes one owner from consideration and increases n by one. Each remaining bare edge not inside Z can be avoided by discarding at most one incident pair.

The induced graph F on Z admits no safe six-set, since it would extend S. The enumeration below forces n ≤ 9+b. The following thresholds are lower bounds on the number of pairs that can be retained under B ≤ 1 at order 24 and B ≤ 5 at order 25. In the last row the lower bound is weakened from two to one.

| a | b | n | Required pairs | Maximum degree used |
|---:|---:|---:|---:|---:|
|24|0|8|7|10|
|24|0|9|5|10|
|24|1|8|8|10|
|24|1|9|6|10|
|24|1|10|4|10|
|25|0|9|3|13|
|25|1|9|4|13|
|25|1|10|1|13|

## Simultaneous pair tests

Represent a retained pair by the unordered pair of its two neighbourhood masks in Z. Each mask is safe by bareness and K₄-freeness. Charge the sum of the mask sizes against the degree capacity in Z.

1. Every safe five-set in F must meet at least one mask of each pair in an edge. Otherwise the five, that pair and the seven other owners give a safe fourteen.
2. A safe four-set Y of F is open to a pair if Y meets both masks independently. If Y is open to two pairs, their four members, Y and the six remaining owners must contain a triangle. It must use one position in each pair and one in Y, since the two pairs together induce a bipartite graph. A possible edge across the two pairs requires that the corresponding two masks intersect independently by K₄-freeness. The union of all such independent intersections must therefore meet every common open four-set. This is a necessary test without requiring simultaneous realisation of all potential cross edges.
3. At each vertex z of F, the degree inside F plus its total number of mask occurrences is bounded by the indicated degree cap. The degree inside F plus the number of retained pairs having z in **both** masks is at most five. Indeed take the neighbours of z in F and both members of each such pair. These form a safe set inside the neighbourhood of z. Adjoin the owners in S other than the ones whose pairs were used. No triangle or bare edge across the two sides was introduced. The size is eight plus the stated sum.

## Finite replay

Compile EightBare.cpp with g++ -O3 -std=c++17 and run with assertions enabled. For b = 0 begin with the empty graph. For b = 1 prescribe a bare edge in the first two positions and never give its endpoints a common neighbour. Every other edge is allowed to be marked, even if it lacks a triangle in F. Add each new vertex in all ways making its current neighbourhood safe and its degree maximum among vertices other than the prescribed endpoints. Reversing maximum-degree deletions among those vertices gives such a labelling for every graph. Track every safe subset. A previous safe set extends by the new vertex exactly when it meets the added mask independently. Reject any extension of a safe five-set. No branch reaches order 10+b.

In the mask stage a degree and triangle key groups possible isomorphs. The checker skips a repeated F only after verifying a full adjacency-preserving permutation taking any prescribed endpoints to themselves as a set. Test all pairs of safe masks with repetition. Sort by cost, breaking ties by mask values. The recursion allows repeated rows and checks compatibility against every previous row. A proposed cost c with t slots still to fill, including the current one, needs at least tc remaining degree capacity. At each step also apply the two per-vertex tests above.

| a | b | n | Labelled graphs | Classes | Compatible prefixes starting at length zero |
|---:|---:|---:|---:|---:|---|
|24|0|8|11116|75|75, 2450, 18965, 24501, 3793, 257, 6, 0|
|24|0|9|792|3|3, 26, 25, 0, 0, 0|
|24|1|8|39641|1348|1348, 58523, 355838, 540941, 328116, 406891, 594266, 0, 0|
|24|1|9|10432|109|109, 535, 195, 1, 0, 0, 0|
|24|1|10|288|1|1, 0, 0, 0, 0|
|25|0|9|792|3|3, 37, 35, 0|
|25|1|9|10432|109|109, 1549, 1880, 43, 0|
|25|1|10|288|1|1, 0|

All final prefix counts are zero. No critical catalogue or high degree distribution enters the finite computation.
