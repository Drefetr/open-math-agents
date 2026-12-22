# Two tight deletions in a triangle-free graph

**Computer-assisted lemma.** The minimum edge counts for triangle-free graphs with independence number at most ten satisfy \(T_{10}(37)\ge101\), \(T_{10}(38)\ge110\) and \(T_{10}(39)\ge119\). Together with the order-39 and elementary refinements in this folder, these give the following comparison bounds by the scalar recurrence.

| \(s\) | Orders | Lower bounds in order |
|---|---|---|
| 10 | 37–39 | 101, 110, 119 |
| 11 | 44–49 | 139, 149, 159, 170, 180, 191 |
| 12 | 51–58 | 178, 190, 201, 213, 225, 237, 250, 261 |
| 13 | 57–67 | 208, 219, 231, 243, 256, 270, 282, 296, 310, 324, 338 |

Each row is a lower bound. No claim of sharpness is needed.

## Inputs and reproducibility

Run `python3 -B Order67LowerOverlap.py` from this directory with a C++17 compiler named `g++` available. This checks the elementary calculations, both catalogues, the order-39 test, all four overlap cases and the strengthened propagation. No numerical solver is involved.

The only external inputs are Theorem 2, Table 5 and the two class counts in Table 15 of [Goedgebeur and Radziszowski, Electronic Journal of Combinatorics 20(1) (2013), #P30](https://doi.org/10.37236/2824). The [31-vertex data](https://houseofgraphs.org/data/ramsey/minramsey/Ramseygraphs_3_10_31_e73.g6) and [32-vertex data](https://houseofgraphs.org/data/ramsey/minramsey/Ramseygraphs_3_10_32_e81.g6.gz) come from the House of Graphs minimal Ramsey collection. The script checks the stored digests. It independently verifies order, edge count, triangle-freeness, independence number at most nine and pairwise nonisomorphism for both lists. Their sizes of 2,657 and 6,592, respectively, match Table 15 and hence establish coverage using that published result. The publisher's exhaustive generation is not repeated.

## At least eight tight vertices

Use the notation and deletion inequalities of Order67LowerFloors.md. For a graph with \(n\) vertices and \(m\) edges at independence cap ten, the nonnegative integer deficiency is
\[
\gamma(x)=m-D_x-T_9(n-1-d_x).
\]
For any \(a,c\), set \(C(d)=d^2+T_9(n-1-d)-ad-c\). We have
\[
\sum_x (\gamma(x)+C(d_x))=(n-2a)m-nc.
\]
Call a vertex **tight** if \(\gamma(x)=0\). The scalar recurrence leaves only the following boundary cases to eliminate.

* At \((n,m)=(37,100)\), choose \((a,c)=(4,78)\), giving budget 14. We have \(C(d)\ge3(5-d)_+\), so \(\sum_x(5-d_x)_+\le4\). If \(d_x=d\le3\), then \(D_x\ge4d+1>100-T_9(36-d)\). Thus every degree is at least four. Also \(C(d)+[d=5]\ge6-d\). Summing and subtracting the deficiencies gives at least \(6n-2m-14=8\) tight fives.
* At \((n,m)=(38,109)\), choose \((a,c)=(3,91)\), giving budget 30. Degrees zero and one would require negative \(D_x\), and a two cannot have \(D_x\le2\) when all degrees are at least two. Each three has \(D_x\le10\), so it sees at least two threes. But \(C(3)=8\) permits at most three such vertices, impossible by triangle-freeness. Again all degrees are at least four. Now \(C(d)+[d\in\{5,6\}]\ge1\). There are at least \(38-30=8\) tight fives and sixes together.
* At \((n,m)=(39,118)\), the separate order-39 catalogue argument has already excluded 117. Choose \((a,c)=(5,87)\), giving budget 29. Degrees zero through two are impossible by the local deletion bound. Any three needs another three since \(D_x\le11\). Two threes cost 28 of the budget, leaving no room for further threes or fours. Then each three has \(D_x\ge3+5+5=13\), impossible. Now \(C(d)+[d=6]\ge7-d\), giving at least \(7n-2m-29=8\) tight sixes.

The upper degree bound is ten by triangle-freeness and the independence cap. Every tight five in the first case and every tight six in the second leaves a 31-vertex graph with 73 edges after closed-neighbourhood deletion. A tight five in the second case or a tight six in the third leaves a 32-vertex graph with 81 edges.

## Matching a pair of residuals

Suppose \(x,y\) are nonadjacent tight vertices of the same tested degree \(d\). Write \(W=N(x)\cap N(y)\), \(w=|W|\), \(A=N(y)\setminus W\), \(B=N(x)\setminus W\), with \(Q\) the vertices outside both closed neighbourhoods. Then \(A,B,W\) are independent sets and \(W\) has no neighbours in \(A\cup B\).

The first residual consists of \(Q,A,y\), the second of \(Q,B,x\). Each residual has order \(N=n-1-d\) and edge count \(E=T_9(N)\). The program chooses each catalogue graph in turn and each possible position of its opposite root of residual degree at most \(d\). This determines the side and \(Q\). It pairs these choices including repetitions and considers every isomorphism between their copies of \(Q\). Iterated neighbour colours are invariant under isomorphism and only filter pairs. The integer mixing functions use unsigned wraparound. Collisions can only admit additional tests. The recursive bijection checks every adjacency and nonadjacency on \(Q\). Reversing the two choices is unnecessary because the program records the eligible position on both sides for each survivor.

Only edges across \(A,B\) and edges from \(W\) to \(Q\) are undetermined. Their combined count is exactly
\[
P=m-2E+e(Q)-2w.
\]
Indeed, the two residual edge sets overlap in \(E(Q)\), and the \(2w\) edges from the roots to \(W\) appear in neither. Within the matched pair the sides have disjoint labels, even when the two input graphs coincide.

## Necessary tests on each match

1. A cross edge is forbidden if its endpoints share a contact in \(Q\). Before enumerating cross edges, test the graph containing every permitted cross edge for independent eleven-sets using both sides and at least three vertices in their union. Such a set survives deleting any of those edges. For each chosen nonempty subset of the first side and nonempty compatible subset of the second, remove their neighbours from \(Q\) and search for an independent set of the remaining required size by branching on the least vertex. The program also checks that current degrees are at most ten. Degrees already at least seven can be charged at their current value since \(C\) is nondecreasing there.
2. If there are \(k\) cross edges, the other \(P-k\) edges must lie between \(W\) and \(Q\). Each vertex in \(W\) needs two through eight such edges. Lower degree four also bounds the missing incidences at each vertex in \(Q\), and the necessary cross incidences on each side. The program enumerates every still-possible cross edge subset, one row at a time. As soon as a side vertex has its final degree \(p\), the current lower bounds on its neighbours' degrees give a necessary test against \(D\le m-T_9(n-1-p)\).
3. Once all cross edges are fixed, each \(i\in Q\) has a known partial degree \(r_i\), missing \(t_i\) edges to \(W\). Try \(0\le t_i\le w\), requiring \(4\le r_i+t_i\le10\) and the same \(D\) inequality using lower bounds on the degrees of all known neighbours and at least four for each new neighbour. The sum of the smallest possible \(t_i\) must be at most \(P-k\). The known side charges and the charges of vertices whose minimum final degree is at least seven must fit the budget. Repeat the independent-set test with the actual cross edges.
4. When \(w>0\), a vertex of \(W\) of degree \(p\) has \(D\ge 2d+4(p-2)\). Take the smallest degree satisfying this inequality and the deletion bound as a common lower bound. Strengthen the lower bounds on \(t_i\) from step 3 using this bound and the already proved lower bounds for all neighbours, iterating to stability. This operation preserves every actual completion by induction. Recheck the side vertices' degree sums.
5. Choose a vertex \(z\) of minimum degree in \(W\). Its degree is at most \(2+\lfloor(P-k)/w\rfloor\). Enumerate all possible independent contact sets \(S=N(z)\cap Q\) of the specified size \(p-2\). With the lower bounds on \(t_i\) from step 4, every \(i\) forced to have \(t_i=w\) belongs to \(S\). Each chosen position with lower bound zero uses one more unit of the remaining total. Check the deletion bound at \(z\) using both roots and the minimum degrees at its chosen contacts. For every pair of nonempty compatible side subsets, exclude their neighbours from \(Q\) and exclude \(S\). An independent ten-set made from the two subsets and the remaining vertices of \(Q\) would extend with \(z\), so the candidate fails. The program retains the match if any candidate succeeds. It requires no simultaneous choices for the other common neighbours. With \(w=0\), step 3 already gives the final test.

All filters are necessary conditions. Retained positions may still be unrealizable.

## Output and contradiction

| \(n,d\) | Matched isomorphisms | Surviving cross edge assignments | Largest number of eligible positions in one residual |
|---|---:|---:|---:|
| 37, 5 | 3,941,091 | 0 | 0 |
| 38, 5 | 7,812,730 | 0 | 0 |
| 38, 6 | 6,726,399 | 58, all with \(w=2\) | 2 |
| 39, 6 | 13,575,382 | 0 | 0 |

At orders 37 and 38 the tight fives induce a clique, hence there are at most two. At order 39 the same holds for tight sixes. This contradicts the required eight at orders 37 and 39.

At order 38 fix a tight six \(x\) and identify its residual with a single catalogue representative. All other tight sixes nonadjacent to \(x\) must appear in distinct eligible positions in this same representative. Thus if there are \(t\) tight sixes, their induced graph has minimum degree at least \(t-3\). For \(t\ge6\), disjoint neighbourhoods at the ends of an edge give \(2(t-3)\le t\), so \(t=6\) and the induced graph is \(K_{3,3}\). Two vertices on one side have at least three common neighbours, contradicting \(w=2\). At most five tight sixes and two tight fives cannot supply the required eight.

The overlap and catalogue tests provide a computer-assisted proof relative to the cited published results. They do not constitute a Lean verification.
