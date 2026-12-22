# Order 28 requires at least 126 individual edges

**H39-M125.** Assume the reduced H = 39 host and an individual edge-minimal witness Q of order 28 as in [Span](Span.md). Write T for the number of triangles of Q. By [the first step](Step124.md) it suffices to rule out M = 125. Then the total degree excess over eight is 26. In particular [H39-T128](Cycle.md) applies to Q and gives **T ≥ 126**. This strict inequality is used in the certificate below. No assumption on triangles outside Q is needed.

Run `bash replay.sh` here, or with existing hash-checked seeds and catalogue run `python3 -B Boundary62.py CACHE`, `python3 -B Short.py` and `python3 -B Steps.py CACHE 125`. The integer check shares source code with the 124-edge test. The extra boundary and survival tests below are enabled only for 125. This proof is computer-assisted outside Lean.

## Two starts at the same centre

Use the tests of [Step124](Step124.md) with the loss limit raised from 59 to 60. The exterior caps remain unchanged. The eight-centre argument with all starts closing and remainder at most 68 now gives s ≤ t−4. Thus 56+s−2t ≤ 52 < 53. The arguments concerning 65 edges in the remainder use its size and the degree ceiling, so are unchanged.

Write H for the link of x, g(v) for the neighbours of v in H and Xᵥ for its neighbours outside H and x. Each start v has a fixed minimal failed blue prescription, as in Span. Suppose it omits x and all of z ⊆ H, including v. This includes the tentative case in which another position is assumed missing and we close the resulting losses. Put

    F = Q − x − z,      Y = Xᵥ ∪ (g(v) minus z).

F contains the failure. A colouring prescribing blue inside Y would restrict to the forbidden colouring on that failure, since Y contains Xᵥ. Y is triangle-free as a subset of the link of v. When |z| ≥ 4, F has at most 23 vertices and |Y| ≤ 11 by the degree ceiling twelve. Thus [Boundary62](Boundary62.md) gives

    M − lost = e(F) ≥ 62 + e(Q[Y]).

This uses the actual loss d + 7|z| + Σ over z of w − e(z). The checker skips the new test when M − lost ≥ 75.

First, Xᵥ spans at least two edges. Partition the link of v into g(v) and the rest. The former is independent by K₄-freeness and x misses Xᵥ. Now each member c of g(v) outside z has a neighbour in Xᵥ. Indeed vc has a second common neighbour besides x, necessarily outside H. Consequently e(Q[Y]) ≥ 2 + |g(v) minus z|.

There is a stronger bound when some other start i has already forced v to survive while x and zᵢ are missing. In that minimal failure v is unprescribed, since v belongs to H. Its link must be strong. Hence the graph induced in Q by Xᵥ together with g(v) minus zᵢ is strong as well. Strength means every cut leaves at least two uncut edges and the graph has at least eight vertices. It persists on passing to a supergraph.

A triangle-free strong graph has at least ten edges. To see this, if it has at most nine, peel leaves and isolates, preserving the cut property. The remaining graph is nonempty, has minimum degree two and has at most nine vertices. [Short.py](Short.py) tries all nondecreasing degree sequences of sum at most eighteen and fills the later neighbours of each position to complete its degree. Reject an edge with an earlier common neighbour and reject degree demands exceeding the remaining slots. All triangle-free cases occur up to relabelling. At each leaf a cut with at most one uncut edge is verified directly. At orders three through nine the respective completion counts are 0, 3, 13, 101, 872, 6,555 and 24,696.

After deleting a single position r from a strong triangle-free graph at least six edges remain. Otherwise write D for its neighbours, an independent set, and O for the rest excluding r. There must be at least two edges within O by the cut separating D. There are at most three D–O edges. If O is bipartite, cut O properly, put D opposite r and choose the orientation on O leaving at most one D–O edge uncut. Otherwise O has a five-cycle, consuming the entire budget of five edges. It again permits at most one uncut edge overall. Both are impossible.

Therefore, with k the number of vertices of g(v) in z but outside zᵢ, use at least ten edges in Y for k=0 and at least six for k=1. Retain the first bound in all cases. If g(v) is contained in zᵢ the strong graph already lies in Xᵥ, giving at least 10 + |g(v) minus z| edges in Y. These statements use two implications for the same graph Q. They require no single failure to omit the union of the two missing sets.

StepSmall.cpp starts with no recorded survivals. A contradiction to the bounds for a tentative additional loss certifies a demand and allows storing the forced set of that start as zᵢ for the retained position. Iterate whenever a new entry is stored or the replacement removes more of that position's common neighbours. Each inference uses a previously established implication. Discarding an old entry can weaken subsequent tests but cannot invalidate its conclusions. Termination follows from the finite size of the link.

## Large roots and reverse prices

Use the large-root tests of Step124 at the new budget. We may discard an all-light link at d = 10,11,12. Start in a component containing an odd cycle, hence having size at least five. Losing all these lights leaves at most seven at x, so x and the other lights disappear too. At least 8d−t ≥ 6d edges are lost by the link degree cap four. Only d=10, t=20 can fit. Every position then has link degree four and |Xᵥ|=3 on the remaining 17 vertices. The path extension through nineteen cited in Span rules this out. We do not use the large-root bound on the number of lights restricted to M ≤ 123.

Use the integer price format of [Step124](Step124.md). The following additions are in [Step125Price.txt](Step125Price.txt).

* At a nine–nine edge of common label h, add (1,1,h,1) for reverse supply and subtract it for demand, at each end. Every demand at one end has supply at the other. Only common positions are assumed unprescribed in this supply test. Prices are nonnegative.
* On an eight–large incidence, let b be the weight of the large endpoint, p the number of common neighbours and l the number of common eights. Subtract p times (0,b,1,0) and l times (0,b,2,0) at the eight and add the same amounts at the large endpoint. Both counts are exact at both ends, including when the large test allows every supply. Thus the signed prices cancel. For p=2 use an additional nonnegative demand and supply price (0,b,3,1), with the same signs as the other eight–large survival prices.

All other entries are as in Step124, including the upper bound on the number of nines. The constant, excess and triangle coefficients are A = 19,082,213,636, B = 20,684,673,704, C = 583,722,237. The sum of true scores is at least

    28A − 26B + 6C(T−125) ≥ 2,798,926.

Each sign and key type is checked in Steps.py. Signed 64-bit arithmetic suffices even for the additional terms since each coefficient has magnitude below 10¹², the two common counts are each at most four and there are at most twelve incidences.

| Degree | Assignments or masks | Passing small assignments | Largest checked score or upper bound |
|---:|---:|---:|---:|
| 8 | 1,040,400 | 518,273 | −38 |
| 9 | 25,385,540 | 3,011,338 | −35 |
| 10 | 738,592 | | −37 |
| 11 | 18,919,616 | | −20 |
| 12 | 504,354,165 | | −24 |

All upper bounds are negative, proving the contradiction. For discovery, prices were chosen on compressed profiles using a linear optimiser and checked after integer rounding. The separate direct replay above processes every labelled assignment and all 882, 14,002 and 278,316 large links before order-specific filters. It requires no optimisation software. The [63-edge improvement](Boundary63.md) is independent of this certificate and used at [126 edges](Lower/README.md).
