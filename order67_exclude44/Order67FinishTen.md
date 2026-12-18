# Order 67 · Excluding degree ten in the 44-high core

Under the [44-high assumptions](Order67Exclude44.md), every minimal noncolourable core Q on the lows has **maximum degree nine**. This is a computer-assisted reduction. The [final argument](Order67Finish44.md) treats maximum degree nine separately.

## Coverage

The [first reduction](Order67Exclude44.md) excludes 22 active vertices and bounds the maximum core degree by ten. There are 23 active vertices, their degrees are at least eight and their total excess over eight is positive. Suppose some vertex has degree ten. Give each vertex weight equal to its degree minus eight. Choose a ten H maximising the sum s of neighbouring weights, breaking ties by the least number e of edges on its twelve nonneighbours R. Let S be its link and t the number of edges in S.

The [34-edge exclusion](Order67Layer34.md) and its dependencies give 28 ≤ e ≤ 33. That proof also excludes maximum residual degree five at H. A smaller maximum cannot give 28 edges. [The two-contact exclusion](Order67NoEight.md) rules out maximum degree eight at every ten, and the [enlargement theorem](Order67Peeling.md) rules out larger degrees. Thus only six and seven remain. This use of H does not require all other tens to satisfy its edge bounds.

## Joint census

For each possible maximum degree use the same [rooted generation and symmetry tests](Order67Layer34.md) as at 34. Run one search for 28 through 33. The lower thresholds on base edges still impose no restriction. At six use total deficit at most 72−56. For a root neighbourhood of size seven allow both nine-links and ten-links. The direct search verifies its successes and preserves timeouts. Every removed case has a local obstruction, a symmetry representative or a checked orientation. The representatives are sorted complete adjacency masks, so a missed isomorphism could increase the work without removing any case.

| Maximum | e | Completed labellings | Local and root tests | After orientation | Representatives | After packing |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 28 | 1,744,304,528 | 90,769,623 | 433 | 266 | 0 |
| 6 | 29 | 1,369,783,804 | 103,062,388 | 2,758 | 1,805 | 0 |
| 6 | 30 | 875,930,900 | 84,994,364 | 11,376 | 7,765 | 1 |
| 6 | 31 | 440,061,734 | 50,164,350 | 31,930 | 21,792 | 0 |
| 6 | 32 | 165,058,700 | 20,560,134 | 55,134 | 37,671 | 0 |
| 6 | 33 | 42,757,559 | 5,535,944 | 54,504 | 36,452 | 3 |
| 7 | 28 | 1,129,503,751 | 55,344,272 | 12 | 10 | 0 |
| 7 | 29 | 1,172,308,830 | 104,440,257 | 450 | 332 | 0 |
| 7 | 30 | 1,059,514,437 | 147,230,341 | 4,210 | 3,401 | 0 |
| 7 | 31 | 825,679,362 | 156,499,941 | 23,117 | 19,531 | 0 |
| 7 | 32 | 548,688,287 | 126,193,003 | 79,900 | 69,238 | 1 |
| 7 | 33 | 307,125,859 | 77,579,387 | 180,441 | 157,085 | 3 |

The two lists have 105,751 and 249,597 representatives. These counts are distinct from the numbers of numerical population profiles.

## A direct bound on row charge at H

Write a,b,f for the numbers of eights, nines and tens, and B = b + 2f. We have B ≤ 24 by the [ambient excess bound](Order67ChargeEight.md). We use only the [initial neighbouring weight caps](Order67Exclude44.md) of 12 at an eight and 11 at a nine, and the edge codegree cap of three between eights.

At a ten H maximising neighbouring weight s, **B − s ≤ 18**. Suppose otherwise. Since B is even it is 20, 22 or 24. Every ten sees at least 10 − s ≥ 29 − B eights. Since a = 23 − B + f, this forces f ≥ 6. Write x,y,z for the numbers of edges of types eight–ten, nine–ten and ten–ten. Counting degrees and neighbouring weights at the tens gives

    x + y + 2z = 10f,     y + 4z ≤ sf,
    (29 − B)f + 2z ≤ x ≤ 6a.

For B = 20 or 22 these inequalities force f = 6 and x = 6a. For B = 24, we obtain 2z ≤ f − 6 since a = f − 1, and

    3f + 12 ≤ 10f − 6a − 2z ≤ y ≤ 5b = 120 − 10f.

Thus f ≤ 8. If f = 8 then a = 7, b = 8 and x ≥ 40. At most 12a − 2x ≤ 4 edges can join eights to nines. Yet y ≥ 36 forces at least four nines with five ten neighbours each. Each such nine has at most one further neighbour of positive weight, so it needs at least three eight neighbours. This is impossible.

In all remaining cases f is six or seven and x ≥ 6a − 1. Since each eight sees at most six tens, all eights see at least five tens and some eight sees six. Its remaining two neighbours must be eights. Each shares at least 6 + 5 − 7 = 4 ten neighbours with it, contradicting the edge codegree cap.

Finally e = 12 + B/2 + t − s by counting edges outside the closed neighbourhood of H. Thus the total row charge satisfies

    P = 40 + s − 2t = 64 + B − s − 2e ≤ 82 − 2e.

This bound holds without any tie rule or numerical profile table.

## The last eight

The replay also checks the same charge maxima against the [earlier contact table](Order67Contact35.md). Use [checked unit packing](Order67Finish36.md) with target 83−2e. The independent verifier checks every removed representative. The eight remaining records are in packedTen.txt.

For five records use the [integer row prices](Order67Layer34.md), with bounds on row count, total charge, incidence at each position and incidence at each edge. The final column includes correction for rounding the prices, with the strict inequality checked using integers.

| Maximum | e | Charge bound | Clause weight | Priced capacity |
|---:|---:|---:|---:|---:|
| 6 | 30 | 22 | 10,439,552 | 10,000,015 |
| 6 | 33 | 16 | 10,006,601 | 10,000,010 |
| 6 | 33 | 16 | 10,506,624 | 10,000,020 |
| 6 | 33 | 16 | 10,098,710 | 10,000,020 |
| 7 | 32 | 18 | 10,472,600 | 10,000,029 |

## Direct exchanges for the last three records

In each of the three remaining records at 33 edges and maximum degree seven, position x = 11 in zero-based order has residual degree seven. It has at most three contacts in S. These contacts contain an edge by enlargement and hence have a centre u meeting every edge, since S is triangle-free. Exchange u and x. The new side is triangle-free and H has just one remaining neighbour outside it, namely u. The new twelve-position residual is obtained by replacing x by u with neighbourhood M minus x, where M is the original row of u. As in [the removal proof](Order67Peeling.md), M is triangle-free, contains x and has size three through seven.

For each of the three records try every such M. All 402 masks in each record admit verified conflict-free orientations after the exchange. The head search is limited to 100,000 nodes and the checker requires success on every mask. Restoring H headless completes the contradiction. This direct test uses neither the local transfer iteration nor the numerical profile table for these three records.

    g++ -std=c++17 -O3 -march=native directTen.cpp -o /tmp/directTen
    tail -3 packedTen.txt | /tmp/directTen

## Independent verification by transfer

The remaining three graphs contain a complete tripartite graph on three triples. The degree-nine-only tripartite argument would not suffice here. Instead use the [weight and local transfer checks](Order67Transfer.md) with the 804 H profiles at e = 33 in domainContact35.csv. The largest compatible charges are 13, 14 and 15. Test the permitted owner and position signatures and all required centres, with up to 100,000 direct orientation nodes per exchange. A failed search keeps the proposed exchange. In each graph at least one position loses every possible weight or exceeds the neighbouring budget. All three are eliminated in the local iteration.

Thus the proposed H cannot exist. The maximum degree of Q is nine, as claimed. The direct charge bound uses the ambient cap of 24.

## Replay

From order67_exclude44 with the sibling proof directories, Bash, GNU utilities, Python 3.10+ and GCC C++17 with 128-bit integers, keep assertions enabled. Run the following according to the starting point.

    bash replayFinishTen.sh --short
    bash replayFinishTen.sh --census /path/to/degree6 /path/to/degree7
    bash replayFinishTen.sh

The short command starts with the eight packed records. The middle one uses the ordered bases and direct survivors, both hash-checked. The full command also regenerates both ranges. JOBS defaults to seven. The census and packing were computed in stages. A second packing and independent verification on the complete saved census reproduced the eight records and the final zero. The normalised output is in replayFinishTen.log. Previous boundaries and catalogues remain dependencies. The graph arguments here are outside Lean.
