# A 29-vertex witness requires at least 127 edges

This is a separate application of [the 28-vertex method](Support28.md) to an individual edge-minimal noncolourable witness in the same reduced H=37 host. No new Lean proof is claimed. Suppose M≤126. The 38 exterior vertices have only one low and admit a good inherited colouring. The same private-group calculation gives neighbour weight caps 19,19,18,18,10,2 at degrees eight through thirteen. At eleven the sum of w+max(w−2,0) is at most 20.

## Thirteen is impossible

In a thirteen-link H the heavy positions have combined weight at most two. Every component is nonbipartite by the signed-spoke argument of Support28. In a largest component of size s≥7, if at most one heavy position occurs, start at it or at any position if all are light. The entire component disappears. When two heavy positions occur they are nines. Each light component within this largest component, after removing the nines, touches at least one of the two. Start at the nine touching at least half of the s−2 light positions by their components. These positions all disappear. At s=13 this leaves at most six positions. Otherwise s is seven or eight, leaving at most four positions in the chosen component. Their graph is bipartite. The other component has size at most six so it has a cut with at most one uncut edge by the seven-position lemma. In all cases the centre disappears.

All lights then disappear. A sole heavy position has at least two light neighbours and weight at most two. Two nines have at least one light neighbour each. Thus all of H disappears. Its edge count is at most 27 by codegrees (sum at most 4·13+2). The loss is at least 13+7·13−27=77 edges, impossible by the 65-edge lemma. Starts in this argument have degree at most ten, so the prescription is within the nine-position limit.

## A common remainder with up to four spare edges

Use the same C as in Support28, including at most one conditional extra start. The remainder has 20 vertices and at most 65+B edges with B=126−65−64+e(H)−Σ_H w≤4 by the light seeds. The assertions and argument here use B≤4.

After the successive deletions of current degree at most three common to all starts, let k be the number deleted and f the number of edges lost. Then f≤B and f≤3k. As before, original degrees are positive. If f≤3, no deleted pair is adjacent and k≤f. Otherwise k≤2f. The total incidences of these k vertices missed into H are at most f plus the number of edges among them, at most f+min(f,⌊k²/3⌋) in the latter case by Turán. Put b=B−f. The remaining graph has at most 65+b edges and at least

    D=max(0,8(20−k)−2(65+b))

units of degree deficit below eight. Here D is local to this calculation.

Each vertex with remaining degree d=4,…,7 and h contacts with the c=|C| starts can be deleted for at least c−h starts. At d=4 it can be deleted for at least c−α(H[C]), since the starts blocking the four-position path restoration form an independent set. Take the maximum of these lower bounds, denoted by t. No positive t is possible at d>b. And each start can pay for at most one such deletion, since two would cost at least seven edges, above b. For this last argument each individual permission persists after deleting the other vertex. An unprescribed vertex of degree below eight remains restorable, and a prescribed vertex admitting the four-position bipartition keeps that bipartition on restriction.

Small29.cpp minimises the sum of h·max(0,d+h−8) over lists with total deficit Σ(8−d)≥D and Σt≤c. It permits every 0≤h≤min(c,12−d) subject to the tests above. Each entry consumes 8−d units of required deficit and t units of available starts. The cost is a lower bound on neighbour weight charged across C. The budget is at most 19c minus the sum of the within-H neighbour weights across C.

Each start must see at least ceil(D/4) deficient vertices less one if b≥4, because all noncontacts are deletable. Each prescription retains at least three vertices by colour swap. At k=1 the present B≤4 gives b≤3 and D≥16, so at least four contacts are already necessary. At k≥2 there are at most 18 remaining vertices, so four prescribed vertices are necessary by the same path argument as in Support28. As in Support28 the total of the shortages for the k deleted positions must fit the missed incidence bound.

## Pricing

The small enumeration, relaxed large-mask test and signs are as in Support28. The light weights and nine weights are allowed up to neighbourhood sum 19. At degrees ten through twelve the budgets are 18,20,10, charging excess above two again at eleven. The loss cap is 61. For each proposed retained U the verifier computes the greatest possible q from both inequalities and rejects it if any retained position loses more than three positions in its link. Each start must have a possible U omitting it.


In Price29.txt the three leading coefficients are 25,186,185 for the constant, 35,241,647 for minus the excess, and 1,104,118 for twice the link edges minus three times the degree. Their contribution is at least

    29·25186185 − 20·35241647 = 25566425,

using triangle rank T≥M and nonnegative prices for demand thresholds. The edge terms sum to a nonnegative number as in Support28. Every surviving local row scores at most zero, contradicting the strictly positive total.

Run `bash Replay29.sh` in this directory or supply the absolute directory of the Round 17 seeds and catalogue. The two input hashes are checked. Small29.cpp generates 105,745 light rows and 1,682,577 nine rows. Fast29.cpp checks these and independently loops over the larger links and masks. The integer price file is sufficient for verification. No floating-point decision is imported.
