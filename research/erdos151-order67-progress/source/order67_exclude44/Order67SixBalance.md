# Order 67 · Balancing edges at six heavy vertices

Under the [44-high hypotheses](Order67Exclude44.md) on the 23-vertex critical core, call a degree-eight vertex light and every other vertex heavy. These degrees refer to Q. The [transfer argument](Order67Transfer.md) gives at least six heavy vertices.

**If there are exactly six heavy vertices, all six are tens. Their induced graph is on the list of 18 masks in sixBalance.txt.** In particular it has maximum degree two or three. The ten maximising neighbouring weight therefore has weight four or six. No surviving mask constitutes a verified graph Q.

## Reducing to six labelled positions

Let f count tens and h count edges among the six heavy vertices. Even degree sum and excess at least eight imply f in {2,4,6}. The number of edges from heavy vertices to lights is 54 + f − 2h. At an eight the number of link edges is at most eight plus the number of heavy neighbours. At a nine and a ten the respective maxima are 16 and 20 from the link catalogue. Hence the sum of link sizes in edges satisfies

    285 + 3f/2 ≤ Σ t ≤ 136 + 54 + f − 2h + 96 + 4f.

The lower bound is three times the number of edges by [triangle rank](Order67Exclude44.md). In particular 4h ≤ 2 + 7f.

Generate every K₄-free graph D on the six heavy positions subject to that bound, marking f positions as tens. Bit zero is pair (0,1), continuing in lexicographic pair order. Order by degree in D then by the indicator of being a ten. Among remaining ties retain a lexicographically first upper triangle. An independent test expands all representatives back to every labelled graph with positions 0 through f−1 designated as tens.

## Matching the ends of every crossing edge

For every light-heavy edge xv record the triple (v,p,j) where v is the **specific** heavy endpoint, p the number of common neighbours and j the number of heavy common neighbours. Use the following two lists of possible contributions.

* At a light root x choose the subset J of the six adjacent to x. It has size at least two since the link has at least ten edges. Embed D[J] as an induced subgraph of each possible eight-link, keeping the labels. Outside J each position has degree at most three and at most one neighbour outside J by the [endpoint and diamond restrictions](Order67Transfer.md). Each v in J contributes its degree in that link as p and its degree in D[J] as j.
* At heavy root v, mark the positions for heavy neighbours in a possible link. Their induced degree sequence must equal the degree sequence of D on the neighbours of v. For each unmarked position take its link degree p and number j of marked neighbours. Repeated triples count with multiplicity. Reject maximum link degree above five. Positions of degree five must be heavy, and at a ten use the [endpoint exclusions](Order67Family37.md) in tenEnds.txt as well. At a ten with neighbouring weight s the residual size in edges is 15 + f/2 + t − s, required to lie in 28 through 38 by the [arbitrary-ten bounds](Order67Family38.md).

At nines and at tens with t at least 18, also use the [triangle test](Order67TriangleNine.md) on each link edge with both positions light. The proof there extends to this setting. The two edges from the heavy root to light corners have codegree at most four by their eight-links. The remaining edge between lights has codegree at most three. The three sets of common neighbours outside the triangle thus have exactly the same size bounds as before. Deleting the light-light edge still witnesses nonempty families at all corners. The projection calculation uses the actual link at the heavy root including all remaining positions, now as many as eight. No degree bound on vertices outside the three corners is needed.

Delete any record containing a triple absent on the opposite side, repeating to stability. A first deletion of a true record would contradict the actual record at the opposite endpoint. An empty list is fatal.

## Integer certificates

Give a triple z a signed integer price P(z), zero if absent. Score a light record by 10000t plus its prices, and a heavy record by 10000t minus its prices. The prices cancel exactly over the 23 vertices. Thus seventeen times the largest light score plus the sum of the six individual heavy maxima is at least 10000(285 + 3f/2). A strict upper bound below this target excludes D. The certificate lines give f, mask, f ten indices, signed difference from target and entries vpj=price. Linear programming was used to discover prices. Only integer comparisons enter the proof.

| Tens | Labelled graphs checked | Representatives | Empty list | Zero prices | Certificate | Unresolved |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1,941 | 96 | 58 | 1 | 37 | 0 |
| 4 | 16,234 | 559 | 112 | 3 | 444 | 0 |
| 6 | 27,611 | 119 | 15 | 1 | 85 | 18 |

## Replay and scope

With Python 3.10+ and assertions enabled, run from order67_exclude44.

    python3 -B sixBalance.py | cmp sixBalance.txt -
    python3 -B checkSix.py

The second command checks labelled coverage, compares the link tables with a second construction using direct projection by spoke strings, and recomputes the 566 integer bounds. Both calculations depend on the earlier link catalogue, endpoint table and criticality inputs. No new Lean verification is claimed. Exploratory mixed integer runs on the remaining masks are not certificates.

A next step for these 18 is to give each light record an extra coordinate for every pair contained in J. Its total must be the pair's codegree less the common neighbours already in D. For a nonadjacent pair of tens the codegree lies in 3 through 7 by [the residual bound](Order67NoEight.md), and is at least four if both links have at least 19 edges and the pair has no common neighbour in D by [the light path lemma](Order67LightPath.md). Branch by the exact link size at the maximum-weight pivot and use signed integer prices with these interval constraints. For larger heavy populations, the mixed-population exclusion here gives no automatic reduction.
