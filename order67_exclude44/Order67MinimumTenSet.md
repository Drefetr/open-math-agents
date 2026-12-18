# A triangle-free ten-set with a minimum number of complementary edges

Assume the maximum degree of Q is nine, it has a triangle-free ten-set, and it has no triangle-free eleven-set. Among all triangle-free ten-sets A choose one minimising the number e of edges induced by its thirteen-vertex complement B. Write d(x) for degree in B and M(u) for the neighbours in B of u in A. Put r(u) = |M(u)|.

**Then e ≤ 32. At e = 32 the maximum degree in B is at most six.** These are mathematical consequences of the earlier degree, codegree and link bounds. They apply to every minimiser. The proof does not assume A contains a full neighbourhood.

## Centres and rows

The neighbours in A of a member u of A are independent in its link. By the independent-set bound in the critical links, at least four other link positions remain. Thus r(u) ≥ 4. Write a for the number of vertices of B of Q-degree eight. Counting the edges between A and B gives the budget

    a + Σ_{u in A} (r(u) − 4) = 77 − 2e.

For x in B let C(x) be its contacts in A. They contain an edge, since otherwise A could be enlarged. In particular d(x) ≤ 7. Call u in C(x) a centre for x when u meets every edge of C(x). Exchanging x for u in A preserves triangle-freeness, and the change in e is r(u) − 1 − d(x). Hence r(u) ≥ d(x)+1, and at equality the exchange gives another minimiser.

If u centres distinct x,y in B, replacing u in A by both x,y must create a triangle. Thus xy is an edge and some other contact w is common to x and y. The edge uw is absent by K₄-freeness. In particular each centre serves at most two positions, since three would form a triangle in its neighbourhood. If u sees all the other contacts of x it cannot be shared.

Every x with d(x) ≥ 6 has two or three contacts. Two contacts form an edge with two private centres. Three contacts form a path with a private centre or a single edge and an isolated vertex with two possibly shared centres. Consequently n₆ positions of degree six require at least n₆ distinct centres with rows of size at least seven. Indeed each private centre counts once and each occurrence of a possibly shared one counts at least half. Positions of degree seven require two additional private centres each of row size at least eight. Thus with nᵢ counting degree i in B,

    8 n₇ + 3 n₆ ≤ 77 − 2e,
    F = Σ_{x in B} max(0,5 − d(x)) = 65 + 2 n₇ + n₆ − 2e.

We will use the following observation. If two adjacent u,v in A have row size eight then they form an isolated edge in A. Their rows U,V have intersection at most four by the edge codegree bound, so |U △ V| ≥ 8. Every y in U △ V with d(y) ≥ 5 has at most four contacts, of which its one contact in {u,v} is isolated in C(y). The other at most three contacts contain an edge, so have a centre outside {u,v} of row size at least six. This centre also works for y in the original A.

## The upper range

For e ≥ 35 the budget is at most seven, giving n₇ = 0 and n₆ ≤ 2, whereas F ≥ 0 requires n₆ ≥ 5. For e = 34 the budget is nine. A single seven would leave no six and make F negative. Therefore n₇ = 0, n₆ = 3 and F = 0. All three centres have row size seven, so one may exchange any six x for a centre u. At least one other contact of x sees u. As the edge xu has codegree at most four, at least three of the six neighbours of x in B miss u. At most two of them were sixes, so a vertex falls to degree at most four in another minimiser. This contradicts F = 0.

## Excluding 33 edges

Here the budget is eleven, so n₇ ≤ 1 and 2 n₇ + n₆ ≤ 3. Hence F ≤ 2 in every minimiser. A seven would have two adjacent contacts. Both have row size eight since each has an A-neighbour. Exchanging the seven with either preserves e. At least four of its neighbours in B miss that centre, since one of the at most four common neighbours is in A. At most one of the four was a six, so the new F is at least three. This eliminates sevens.

Write k = n₆. Then 1 ≤ k ≤ 3 and F = k−1. If a six x has a path of contacts with centre u, its row size is exactly seven since u has two neighbours in A. Exchange x for u. The edge xu already has two common neighbours in A, so at least four neighbours of x in B miss u. At most k−1 were sixes. The new F is at least 4−(k−1), so k must equal three.

If k = 1 the two centres of the six must therefore be adjacent and both have row size eight. Indeed if either had row size seven, an equal exchange would lower the degrees of at least three fives. Now U △ V from the isolated-edge observation consists entirely of fives. Only three units of row budget remain outside the two centres. At most one further centre has row size at least six and it cannot serve eight positions.

If k = 2 neither six has a path of contacts. Each requires an adjacent pair of centres. There are at most three distinct centres, so a centre u is shared. The two pairs cannot coincide since shared positions are adjacent and K₄-free. Thus u has two neighbours in A and row size seven. Exchanging one six for u lowers the degrees of at least three of its neighbours in B. The other six sees u and is not among them. This forces F ≥ 3.

### Three sixes

If k = 3, there must be exactly three distinct centres of row size at least seven. Every six has a path of contacts. Indeed a two-contact position would consume two private centres, exceeding the budget. If any single-edge-plus-isolate positions occur, draw their pairs of centres as edges on the three centres. These pairs are distinct, and equality in the preceding count forces every used centre on these edges to be shared twice. This gives a cycle in a triangle-free graph on at most three vertices, which is impossible.

Write x,y,z for the sixes and u,v,w respectively for their centres. The centres have rows of size seven, and C(x) consists of u and its two A-neighbours, with corresponding statements for y,z. In the equal exchange of x and u at least four B-neighbours of x miss u. Since F ≤ 2 after the exchange, these must be exactly y,z and two fives, which we call Pₓ. In particular x,y,z form a triangle by applying this conclusion at each six. The centres are pairwise nonadjacent, since for example uv would imply that u sees y and v sees x. Both see their own sixes.

The two fives in Pₓ become fours. Since the new F is at most two, every pre-existing deficit must disappear. Thus the old F = 2 came from two fours, each seeing u and missing x. The same holds at every exchange, so both fours see all three centres. This reasoning holds in every minimiser with three sixes. In particular the exchanged minimiser has F = 2 and hence also three sixes. Its three high rows belong to x,v,w. Indeed the rows other than that of u do not change in size because C(x) minus u is exactly the set of A-neighbours of u, and the new row of x has size seven. The two new fours must see all three new centres. Thus Pₓ sees v and w and misses u. The sets Pₓ,Pᵧ,P_z are pairwise disjoint.

It follows that the seven B-neighbours of u are precisely x, the two original fours and the four positions in Pᵧ and P_z. Thus x sees y,z, the two members of Pₓ and exactly two further members of Pᵧ and P_z. Across the three sixes there are six such further incidences. Each position in the three pairs can occur at most once as a further incidence, since it sees its own six and cannot see the whole triangle. Therefore each occurs exactly once.

Take a position h in Pₓ. By symmetry it sees z and misses y. Exchange y for v. Since h sees v it becomes a six. The three centres are now u,y,w, of which h sees only w. Thus h sees w and both A-neighbours of w. These neighbours did not change, as v misses w and y misses w. But z sees w and the same two neighbours, and hz is an edge. This gives a K₄ using either neighbour, a contradiction.

## Excluding sevens at 32 edges

Here n₇ ≤ 1. A seven would force n₆ ≤ 1, F = 3 + n₆, and an isolated pair of adjacent owners of row size eight. Outside these two owners at most five units of row budget remain, so there are at most two other rows of size at least six. The isolated-edge observation needs them to serve at least 8−F positions. If n₆ = 0 this is at least five, impossible. If n₆ = 1 its contacts must form a path, since the seven already uses two private owners and two more rows of size seven exceed the budget. A path centre cannot be shared. The remaining centres can then serve at most three positions in all, whereas at least four are required.

## Degree five at 32 edges

Under the same hypotheses an extremal B with e = 32 must have maximum degree six. Its mean degree is 64/13, and seven was excluded above. We give a computer-assisted exclusion of maximum degree five. In that case B has twelve fives and one four.

For each admissible eight- or nine-link of maximum degree at most four delete contacts containing an edge, leaving five vertices. Relabel within degree classes for a list of 14 distinct bases. The same script produces 35 six-vertex bases for future checks. They do not enter this exclusion.

Root at a five whose neighbourhood has largest base index in file order. For every base index the lookup table includes all permutations of its vertices using the full upper-triangular adjacency code. Put the root at 12 with its five neighbours at 0 through 4. Insert the seven remaining vertices, ordering their masks on the base by decreasing size and then decreasing value. As in the twelve-vertex census, keep a lexicographically largest such sequence under automorphisms of the base. If an automorphism fixing all earlier masks increases the next mask, then sorting the images can only improve that sequence. This justifies the stabiliser test in base13.hpp.

For the next mask try every permitted subset of previous inserted vertices. An inserted vertex may see only vertices of degree below five. Its new neighbourhood must be triangle-free. Its base neighbours in common with any adjacent previously inserted vertex must be independent. Already complete degree-five neighbourhoods must be in the base catalogue, at indices not exceeding the chosen root's. An edge has at most four common neighbours.

With E edges placed and n vertices to insert, the additional edges are at most 5n. If the next base mask has size k and j vertices outside the base and root have been inserted, the additional edges are also at most n(k+j)+n(n−1)/2. Count remaining capacity on each placed vertex of current degree p as at most min(n,5−p), adding n(n−1)/2 for pairs still to insert. Each placed vertex contributes at least max(0,5−p−n) to the final deficit of one. These tests and the immediate bounds after a candidate insertion leave 5,969,121 completed labellings.

After the final checks 4,494,021 go to the verified head search. Of those, 2,729 survive its 2,000-node limit. Relabelling and comparing the complete adjacency lists leave 565 representatives. No time limit certifies nonexistence.

Every verified orientation of B must have a conflict covered by one of the ten triangle-free rows on A. Here the total row charge satisfies

    Σ (r(u) − 3) = 117 − a − 2e − 30 ≤ 23.

Apply the unit-packing argument on thirteen positions with 24 demands, permitting every triangle-free row of size four through nine. The independent verifier rebuilds the red edges and conflicts of every witness and checks all 8,192 masks, restricting the charge inequality to the required sizes and triangle-free masks. The first packing order excludes all 565 representatives.

Run the following in the proof directory with the sibling order-eight and order-nine link data, Bash, Python 3.10+, GNU utilities and GCC C++17 with assertions enabled.

    bash replayMin32.sh

The unresolved case at this boundary has between one and four sixes. No lower edge count is excluded by this computation.
