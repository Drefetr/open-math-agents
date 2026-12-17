# Order 67 · propagation between pivots

This continues [the residual census](Order67Census.md) under the same hypotheses. In a hypothetical 44-high example, take the edge-minimal noncolourable core Q on the 23 active lows. Write a,b,f for the numbers of vertices of degree eight, nine and ten. A vertex of degree 8+w has weight w. Write B=b+2f. At a pivot v put S=N(v) and let R be the graph on its nonneighbours other than itself. Let t and e be the edge counts in S and R, and s the total weight in S.

**Results.** At every ten, 28≤e≤38. At a nine maximising e when the maximum degree is nine, 35≤e≤42, with at least 36 edges if b=18. In either branch at least six vertices have degree above eight. The 44-high exclusion is still open.

## Two inequalities on the heavy vertices

Here “heavy” means a nine or ten of Q. These vertices are all ambient lows. Put H equal to the heavy set, h=e(Q[H]), g equal to the number of edges between nines, and c=9b+10f−2h. Write T₈ and T_H for sums of link edge counts over eights and over H. Let K be the sum of codegrees on edges inside H. Then K≤5h−g by the codegree-five result and the two-endpoint test at two nines. The latter uses only the endpoint links, which have order nine even in the presence of tens.

For a vertex of degree eight let J be its heavy neighbours, j=|J|, q the number of link edges within J and D the sum of link degrees over J. The other positions have link degree at most three and at most one light neighbour in the link by the light diamond and endpoint tests. Enumerating these markings in lightBound gives

    link edges ≤ 8+j,      D ≤ 3j+2,      D ≤ 6+j+2q.

In particular, the middle bound follows directly from the seven eight-links since at most two positions have degree four. Summing gives T₈≤8a+c. The sum of q counts one light common neighbour per incidence at an edge in H, hence is at most K. Counting the link degrees on the heavy side gives

    2T_H = Σ D + 2K ≤ min(3c+2a+2K, 6a+c+4K).

By the rank lemma, 3m≤T₈+T_H for m=92+B/2. Consequently

    552+3b+6f ≤ 18a+5c+2K ≤ 414+27b+32f−2g.

Thus **24b+26f≥138+2g**, which forces b+f≥6. The second bound likewise gives **2b+2f+14h−4g≥46**. Using instead T_H≤16b+20f gives **31b+38f−4h≥184**. These bounds are independent of the residual census at 26, 27 and 39.

Four degree populations from the preceding numerical file disappear. In (a,b,f) order they are (19,0,4), (18,2,3), (18,0,5) and (10,0,13). The last one fails directly since every ten can have at most five neighbours of weight two. This requires at least 65 edges to eights, which can receive at most 60 by the neighbouring weight bound.

## Changing the pivot constrains every row

Fix a ten v. Write Mᵤ=N(u)∩R for each u in S. Every residual vertex sees an edge in S. For any **other ten x in R**, put Y=V(R) minus x and its R-neighbours. Then

    x ∈ Mᵤ   or   Mᵤ meets Y.

Indeed, if u misses x then both u and v are in the residual at x. If u also misses Y, all neighbours of u in that residual besides v belong to S and see v. They are independent by K₄-freeness. This gives a removable neighbourhood, contrary to [the deletion theorem](Order67Peeling.md). Equivalently no row can be contained in N_R(x). This applies even to rows that never serve as exchange centres.

For y in Y, write cᵧ=8+wᵧ−d_R(y). In the residual at x, y has degree at most d_Y(y)+cᵧ, so that quantity is at least three. At equality the neighbourhood must contain exactly one edge, so its known subset N_Y(y) cannot already span two. Also x,y have at most 5+wᵧ common neighbours in Q. In particular wᵧ is at least their internal codegree minus five, and a row containing both contributes another common neighbour. Summing the row condition gives Σ over Y of cᵧ≥d_R(x), since d_R(x) members of S miss x. These tests propagate each newly forced ten to all other positions.

## Sparse endpoint

Use the nondecreasing degree generation, symmetry tests and checked head orientations of the preceding census. At 26 edges all 64,518,392 completed labellings from 94 degree sequences admit verified orientations. At 27 edges the 123 sequences give 146,138,980 completed labellings, of which 133 do not pass the bounded screen. Relabelling them with denseCanon.cpp leaves 46 representatives. The code compares complete adjacency masks after relabelling, so failure to merge equivalent graphs could only add work.

For each representative clauses12.cpp applies the previous conflict search with twelve positions and space for all 220 possible triangles. It rebuilds the red graph and checks the internal triangles. Use only orientations with exactly one possible conflict F. For each such F some S row must contain it. Take all triangle-free masks of size 4 through 7 whose current lower weight sum is at most ten, since the row owner already sees v of weight two. At a vertex compute the minimum number of these masks covering its forced sets. Add the internal degree to raise its degree lower bound. At an edge use only sets containing both endpoints and add the internal codegree. A missing row or an impossible degree, neighbouring weight or codegree suffices. Recompute after weight increases. Eight representatives exceed the edge bound and 38 fail the weight tests.

## Dense endpoint

At 39 edges the maximum residual degree is at least seven. The base list in denseLinks.py already includes the 39-edge threshold. Use the corrected [dense generation bounds](Order67Census.md) without changing them. The 32 shards partition the base list. Counts before deduplication are labellings.

| Stage | Remaining |
|---|---:|
| Completed 39-edge labellings | 1,580,454 |
| After removability and codegree | 1,296,954 |
| After direct orientation | 688,568 |
| Distinct representatives | 92,167 |
| After internal neighbourhood signatures | 86,333 |
| After weights | 85,720 |
| After pivot propagation and local centre tests | 10,529 |
| After simultaneous weights and charged exchanges | 223 |
| After increasing the head search budget | 24 |
| After owner and contact tests | 5 |
| After embedding contacts together | 0 |

### Local tests

For x in R let C=N(x)∩S. When it has two or three vertices it contains an edge and has a centre meeting all its edges. The prior exchange proof applies to each such centre u. A successful orientation after replacing x by u rules out that row at that centre. If R−x misses the eleven-position exception signature, the new vertex cannot be removable. For two contacts both are centres. Each row touches an internal neighbour of x, their intersection is independent, every internal edge at x has an internal common neighbour and every such edge with just one requires its other endpoint in at least one of the rows.

The charge of a row M is |M|−3. The total charge is P=40+s−2t. Use the previous necessary rooted signatures at x and at the owner. For a pair of centres respect their combined charge. Start at lower weights from induced link signatures. At each position raise the lower weight when a trial degree fails. Use the pivot conditions above as soon as weight two is forced. Try all population rows and assignments respecting the lower bounds and neighbouring weight limits. Reduce the charge upper bound to the largest still possible and allow only owner weights present in at least one such profile. Repeat to stability. This deliberately permits different local tests to use different completions.

### Simultaneous tests

For a fixed weight assignment use the actual charge and available owner weights from its profile. Check the slot and light-edge bounds of the previous census, the new pivot conditions, and the degree budget at every ten. The arbitrary-pivot run uses the earlier lower bound e≥26 at the other tens, so their neighbouring weights are at most 32+B/2−26. The optional extremal mode is disabled throughout the proof.

Select a still required position and branch over admissible rows through it. A row can meet several obligations at the cost of a single charge. Always charge for both contacts when there are two. One suitable centre suffices for a three-contact obligation. A row may be credited optimistically wherever it could be a centre. This relaxation preserves any genuine solution, since a credited obligation need no longer be pursued. Two-contact positions require a valid pair among any incident selected rows. Repetition of masks is allowed. In the first joint test, require only positions whose deletion misses the exception signature, so every selected row costs at least one. The stronger test on the 24 candidates includes all two- and three-contact positions and permits size-three rows. A selected row may not exceed any of its members’ contact counts. The sum of the least possible owner weights of selected rows may not exceed s.

In the owner link remove v and its neighbours. For each distinguished row member i record the row signature and the number q of its neighbours among the removed neighbours of v. This is exactly its contact degree at that owner, namely the degree of the owner inside Cᵢ. Test compatibility with the owner weight, total row weight and remaining weight capacity at each member. In particular both members of a two-contact set have q=1. A centre in a three-contact set has q=1 or 2. A row cannot add a common neighbour to an internal edge already at its endpoint codegree limit.

Finally incidence.py embeds the entire residual neighbourhood of each required i as an induced subgraph of each possible full link at i. Each remaining link position records its degree within Cᵢ and its mask on the internal neighbours. For two or three contacts, their degrees completely determine their mutual adjacency and which positions are centres. Store all subsets of these tuples. The selected rows touching i must fit **one** tuple together, including repeated masks when present. Adjacent owners must have independent row intersection. Each selected position used as a centre in this tuple must pass its direct exchange test. The five candidates in last39.txt all fail.

Direct exchange budgets are 3,000, 10,000 and then 100,000. Every successful orientation is verified. A failed orientation search keeps the row. The joint search keeps a case on exceeding 2,000 recursive calls per assignment or 5,000 eligible assignments, increased to 50,000 and 200,000 in the stronger stages. No exclusion relies on exceeding a budget. All masks fit in twelve bits. The final tuple encodes each mask with two further bits for its role, and sorts three such fields in a 64-bit unsigned integer. An isolated contact with empty mask can coincide with padding, which only relaxes the membership test.

### Separate nine- and ten-link restrictions

The order-nine endpoint screen remains as in the prior proof. tenEnds.py applies the same four-common-neighbour test to rooted ten-links against all eight-links. A position of degree five also cannot be an eight. Of the 866 ten-links with maximum link degree at most five, 782 have at least one position forced above degree eight. For t≥17 only 14 of 130 links permit all ten neighbours to be eights. These are necessary local masks for future generation. The 39-edge proof does not require this additional table.

## Synchronising numerical profiles

syncDomain.py starts with censusDomain.csv and the new intervals. For each degree class, sum possible pairs of counts of neighbours in the other classes, retaining the largest link-edge sum for each aggregate pair. The operation is repeated integer addition with a maximum at equal keys. At eights use the light-link marking table. At nines in the presence of tens allow up to 16 link edges, with neighbouring weight at most eleven. Within each class the remaining degree sum must be even. The nines and tens separately satisfy the K₄-free Turán bound. The eights induce a diamond-free graph. If triangle-free they have at most floor(a²/4) edges. Otherwise remove a triangle, losing at most a edges since every other light vertex sees at most one of its members. This gives the recursive upper bound in diamond.

Match the two counts of edges between eights and nines, then match both classes’ edge counts to the tens. Apply the heavy codegree bounds above and require the sum of the possible link sizes to reach 3m. For a specified ten-pivot profile with k neighbouring tens, the other k adjacent tens must have at least one ten neighbour. The other f−1−k tens can have at most f−2. Use all still possible profiles at these vertices. Remove profiles without an aggregate witness and repeat to stability. For an extremal choice require every other ten to respect the same ordering. In the two side budgets of the deletion proof replace eleven at a ten by the smaller applicable bound, s for a maximum-weight pivot or 32+B/2−e for a minimum-edge pivot.

With no tens use the order-nine forced positions from endpoint44.txt. Every other nine has t′−s′≤t−s at the maximising pivot. Split adjacent and nonadjacent nines as above, count both sides of the eight–nine cut and check rank. This eliminates the six remaining b=18, e=35 profiles.

| Choice in syncDomain.csv | Pivot rule | Profiles |
|---|---|---:|
| any10 | Any ten | 10,754 |
| min10 | Minimise e among tens, breaking ties by maximum s | 9,933 |
| heavy10 | Maximise s among tens, breaking ties by minimum e | 8,448 |
| max9 | Maximise e among nines when f=0 | 186 |

The three ten rows are alternative ways to select a pivot. Do not add their counts or apply both extrema to one pivot. At 38 edges, 264 arbitrary profiles remain, with 79 for min10 and 73 for heavy10. The tables assert no graph realisability.

## Replay and open target

Run in order67_exclude44 with the prior catalogues and proofs in place. Use Python 3.10+, Bash, GNU utilities and GCC C++17 with assertions enabled. No new SAT solver, nauty installation or Lean work is required.

    bash replay27.sh
    bash replay39.sh
    bash replaySync.sh

The short checks are bash replay27.sh --exceptions and bash replay39.sh --short. The first uses exceptions27.txt. The second starts at candidates39.txt. The dense checkpoints give e, the initial charge bound and twelve adjacency masks in vertex order. The sparse list omits the charge column. Bit j selects vertex j. transfer.sha256 binds the dense stages. tenEnds.txt gives the zero-based catalogue index before filtering for codegree five, the link edge count and the forced positions. All new graph arguments are computer-assisted or mathematical. The existing Lean files cover only the previously stated arithmetic.

The remaining problem is to exclude the 28–38 range at ten and 35–42 at a maximising nine. The numerical targets remain e≤21+B/2−s at a ten and max e≤floor((41b+b²+183)/(2b)) at nine. In particular, a next test at 38 edges can select heavy10 and use the same maximum-s cap at every other ten. The 39-edge base generator must be widened before using it at 38, since denseLinks.py contains a threshold specific to 39. The thirteen-vertex census remains incomplete. These results do not establish h≤43.
