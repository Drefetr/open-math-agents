# Rechecking the private-group inputs at 44 and 45 highs

The [initial reduction](Order67Exclude44.md) also uses private-group tables from two earlier calculations which were distributed separately from the branch. Their proofs, programs and inputs are included in [the 93-edge folder](prior/order67_forty_six_exclude93/Order67Exclude93.md) and [the 94-edge folder](prior/order67_forty_six_exclude94/Order67Exclude94.md). Only the private-group results are used here. The old 46-high exclusions in those notes are superseded by the [21-vertex core argument](../order67_exclude46/Order67Exclude46.md).

With d anchors, put h = 13 − d. The comparison graph F is triangle-free, and any independent set in W together with i of the private groups has size at most h+i. This follows by appending the d−i omitted anchors. Thus the table inputs depend on d, the number of vertices in W and these same independence conditions. They apply equally to the outer class containing one inactive low. The q index in the old tables is 46 − |W|. At an outer class of size 44 or 45 take the current q plus two or one, respectively.

| Anchors | Orders of W, decreasing | Upper bounds on total private size P |
|---:|---|---|
| 8 | 17, 16 | 25, 28 |
| 9 | 13, 12, 11, 10 | 18, 28, 31, 34 |
| 10 | 8, 7, 6, 5 | 31, 32, 34, 39 |
| 11 | 5 | 22 |

For the last row W is a five-cycle, since each degree must be two. In an independent private triple every vertex of W must see at least one member, by the bound three for one group. It cannot see two, since these together with its two neighbours in W would be independent. No two vertices of W can share their unique member. Adjacent vertices would make a triangle and nonadjacent ones together with the other two members would give an independent four-set. This is impossible, giving P ≤ 22.

## Regenerating the private-group bases

The earlier programs use Ramsey graph lists. Here privateBases.cpp generates the required lists independently of the supplied data. For a triangle-free graph of independence number at most h choose a minimum-degree root. Its d neighbours are independent and its m nonneighbours induce a graph with independence number at most h−1. Thus d ≤ h and the elementary recursive order bound is L(0) = 0, L(h) = 1+h+L(h−1).

Generate that m-vertex graph recursively. Try all multisets of d independent masks into it, one per neighbour, each of size at least d−1 and at most h−1. For every independent set of the m positions its size plus the number of masks avoiding it must be at most h. Check this after each placement. With k masks placed every old position must still be able to reach degree d with the remaining d−k masks. If its current degree is k it must occur in the next mask, and if it is h it cannot occur. Total remaining deficit to degree d is at most (d−k)(h−1), and total available degree to h is at least (d−k)(d−1). These tests follow from the mask sizes. A signature groups candidate duplicates. An actual adjacency-preserving permutation is required for merging.

There are no outputs at (order,h) = (18,5), (14,4), (9,3), (6,2). At (5,2) the sole output is the five-cycle. The remaining 3,050 generated graphs across the ten sizes in the first three rows are each matched to a distinct graph6 entry by matchPrivate44.py, using a second permutation check and comparing every adjacency mask under the completed map. This also checks agreement of the two earlier sources for order twelve.

## Verification

With Bash, GCC supporting C++17 and OpenMP, Python 3.10+ and assertions enabled, run

    bash replayPrivate44.sh

The script regenerates and matches the base graphs, runs the three earlier private-group programs, and compares their full outputs against the original records. It does not run the historical Lean arithmetic files. The graph arguments and verification remain outside Lean.
