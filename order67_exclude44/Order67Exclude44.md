# Order 67 with 44 highs

**Completed result.** The [closing proof and replay](Order67Finish44.md) exclude 44 highs, giving h ≤ 43 under the hypotheses below. The rest of this document records the first reduction and its proofs. All numerical domains below are historical. The [four-profile stage](Order67ProgressNine.md) and the [35-edge stage](Order67Progress35.md) are retained for comparison.

See [the 36-edge exclusion](Order67Finish36.md) for the bound 28 ≤ e ≤ 35 at the ten maximising neighbouring weight.

See [forced tens at degree seven](Order67Triple36.md) for the latest reductions at 36 edges.

See [paired exchanges at 36 edges](Order67Paired36.md) for the degree-eight exclusion and the required ten at residual degree seven.

See [the exchange bound and six-regular exclusion](Order67Balance36.md) for the preceding reduction at 36 edges.

See [the 37-edge exclusion](Order67Family37.md) for the reduction at a ten.

See [the 38-edge exclusion](Order67Family38.md) for the previous reduction at a ten.

See [the pivot propagation proof](Order67Transfer.md) for the latest intervals, population bounds and remaining profiles.

See [the residual census](Order67Census.md) for the subsequent edge bounds and remaining profiles.

See [the subsequent residual-neighbourhood proof](Order67Peeling.md) for the stronger degree and edge bounds and updated search domain.

## Initial reduction

This is a partial computer-assisted reduction from the published 7ff10d26d06d9df58900d720768c423692dfdd03 result, under its unchanged hypotheses. G is K₄-free on 67 vertices with no safe fourteen-set and no good colouring of its marked graph. Use the definitions, criticality inputs and prior exclusions in [the previous proof](../order67_exchange45/Order67Exclude45.md). In particular any minimal core Q has minimum active degree eight, total excess at least eight and at least 22 active vertices. A high has at least six bare neighbours and hence at most seven marked neighbours.

## The 22-active case is impossible

Use the active set L itself as the inner class. Let Y be its complement, including the single inactive low z. The marked graph on Y is colourable. Otherwise a minimal obstruction there has minimum active degree eight, but only z could have that many marked neighbours. Thus the graph F on Y consisting of the ambient bare edges there and one colour of the marked edges is triangle-free and every independent set is safe.

This is the only property of the outer class needed besides its cardinality. Here are the details of the transfer.

* Overlap bounds ambient degrees **within L** by ten, since each such neighbourhood is a triangle-free enlargement of the core link. All are at least eight. Count outer contacts at u in L as the number of high neighbours plus the indicator of adjacency to z. This total is at most 13−d(u) ≤ 5.
* At each root use its ambient L-neighbourhood S. Count z once among unreached, private, marked single or multiple contacts according to its actual ambient edges to S. It contributes exactly its number of contacts to walks. Private groups are independent since their anchor edges are bare. Marked singles at an anchor induce a triangle-free graph on at most five vertices. Selecting maximum independent subsets and adjoining the unreached vertices gives W of order 45−q. For any anchors I, an F-independent set in W and the corresponding private groups extends S minus I safely. Thus the same private-group tables and the same marked-single correction apply, including the penalty for anchors with five marked singles.
* The corrected coverage bound 7k+4 applies also to z with k neighbours in L. For k≥3 use 22, for k≤1 use 10k. For k=2 adjacent contacts both are marked, giving at most (3·22+20)/5. For nonadjacent contacts the union has size at most 18 by overlap at any degree-ten endpoint, or by summing two degrees at most nine.
* Consequently the minima 59,71,80 and walk minimum 41 at a ten in the [exchange proof](../order67_exchange45/README.md) hold verbatim. The aggregate inequality in Order67Rank22.excess_cap gives B≤22. At a core ten the two inner neighbourhoods agree, so 41≤w≤50−s gives s≤9. There is no need to relax either bound.

All subsequent ten-pivot tests use Q alone. The exact cover and simultaneous-pivot replay gave the same four arbitrary codes and zero survivors for f=6 through 11 (1, 4, 46, 1142, 88634, 33827 graphs). For maximum degree nine, link extension, diamond, rank and the order-22 overlap bound are intrinsic. The small-degree deletion uses only Q, as do the K₃,₃,₃ exclusion, row widths, exchange masks and packing at vertex zero. A fresh replay on the published eleven-position list gave 66924 exchange or degree exclusions, 9 tripartite, 67 ordinary overloads and 67 packing exclusions. The enlargement, extremal census and completion of §§3–5 of the previous proof depend only on those intrinsic conditions. We invoke the existing census and completion results, without repeating the billion-graph scan. This rules out 22 active vertices even when the outer class contains z.

## The order-23 rank bound

For maximum degree nine, let a,b count eights and nines, c count cross edges and T₈,T₉ be the respective sums of link edges. The two-endpoint extension and diamond marking checks from caps.py are independent of order. They give edge codegree at most four, at most three for two eights, and T₈≤8a+c. As before T₈+T₉≥3m by the triangle-edge null-vector argument. For a nine v with link size in edges t and s neighbouring nines, the number of edges on its thirteen nonneighbours is 20+b/2+t−s. Summing over nines gives

    2E = 22b + b² + 2T₉ + 2c ≥ 41b + b² + 184.

Hence a maximising nine has at least 35 residual edges since 4(b²−27b+184)=(2b−27)²+7. Order67Rank23.lean verifies the arithmetic implications only. This bound does not apply to arbitrary nines.

## An ambient degree cap and neighbouring weights

We now have exactly 23 active lows L. Use the 44 highs for Y and the comparison graph F as above. Set d(u)=deg in G[L], outside degree t(u)≤13−d(u)≤5 and core weight b(u)=deg_Q(u)−8. At an ambient low root of inner degree d take S=N_L(v) and w=Σ over S of t(u). Use c for reached highs, s for marked singles, P for private (bare) singles and j for the number of selected marked singles as in [the 94-edge argument](prior/order67_forty_six_exclude94/Order67Exclude94.md). Put q=c−j. Then W consists of the selected and unreached highs, with |W|=44−q. For every subset I of anchors, the independence number on W and their private groups in F is at most 13−d+|I| by safe extension. Hence

    2c ≤ w+P+s,    max(2q,3q−P) ≤ X = w+c−s/5 ≤ 2w.

In detail, each group of marked singles lies in a triangle-free link on at most five positions. Taking maximum independent subsets gives 5j≥2s and s≤2j+r where r counts groups of five. Those r anchors have no private singles. Thus w≥2q−P−r. All private groups are independent and of size at most 14−d.

The private tables in [the 93-edge proof](prior/order67_forty_six_exclude93/Order67Exclude93.md) apply at index q+2. The inputs are the same order of W, the same 13−d, the same number of anchors and the same one- and multiple-group independence inequalities. No assumption about the other low vertices enters those tables. The listed P bounds suffice until 2q alone suffices.

| d | minimum q | successive P bounds starting there | minimum X used | minimum w used |
|---|---:|---|---:|---:|
| 8 | 27 | 25 | 56 | 28 |
| 9 | 31 | 18, 28, 31 | 68 | 34 |
| 10 | 36 | 31, 32, 34 | 77 | 39 |
| 11 | 39 | 22 at 39, otherwise 33 | 87 | 47 |

For eleven, P≤33−3r. When q=39, W is a five-cycle, so the private-triple exclusion from that proof gives P≤22 as well. Combining both bounds on P gives the stated walk minimum. For thirteen, q≥44 and P≤13 give X≥119 while w+c≤65+44.

**Twelve is impossible.** Here q≥42, P≤24−2r and w≤60. Thus 60≥w≥2q−24+r forces q=42, r=0 and P=24. Every anchor has an independent private pair. W is an edge yz in F. Each of y,z must meet each private pair in F, since otherwise there is an independent triple with that single group. They cannot share a neighbour. Consequently their F-neighbourhoods are disjoint independent sets of size at least 13, hence safe. The root v has at most one high neighbour, so it is anticomplete to one of these sets. Adding v gives a safe fourteen-set.

At every core vertex v we therefore have

    Σ over Q-neighbours u of b(u) ≤ 5d(v)−w ≤ 12,11,11,8

respectively at ambient degrees 8,9,10,11. Indeed t(u)≤5−b(u), and all weights are nonnegative. Since this list is nonincreasing, it is safe to index it by **any lower bound** on the core degree, starting at eight.

## Two exchanges exclude every enlargement to eleven

Claim that for any v, a triangle-free set A in Q avoiding v and containing its entire neighbourhood has size at most ten. Otherwise shrink to eleven, possible by the preceding bound. Let R be the eleven remaining positions besides v and A. We use only the core, its degree bounds and the neighbouring weights just proved.

### Orientation and first-round scope

Use the head rule from [the 46-high proof](../order67_exclude46/Order67Exclude46.md). An orientation here means a choice of at most one adjacent head per vertex. The chosen edges are red and the other internal edges blue. Require no monochromatic internal triangle. Colour A blue. For a cross edge colour it blue exactly when its residual endpoint has a head adjacent to its A endpoint. A conflict is a triangle-free four-set consisting of a blue edge and its two heads. For every valid choice of heads at least one conflict must lie in one row, where a row is an A vertex's neighbourhood on the residual positions. Otherwise the colouring extends. Every row is triangle-free.

The starting exception list is the published 1,001 graphs on eleven positions. Its completeness uses the prior 138,892,304-graph census. A residual with a verified conflict-free orientation would give a colouring. The same test works if one extra vertex outside A has at most two neighbours on the residual positions. With no internal triangle leave it headless. Otherwise point it to one of its two neighbours. The other is adjacent to the head, so no new conflict arises. This also justifies padding a smaller residual by isolates and restricting a successful orientation.

The first round computes necessary conditions for **either** of these situations.

* A has eleven vertices and the extra vertex has at most one neighbour in R.
* A has twelve vertices and there is no extra vertex.

For each published code, scan.cpp in force mode supplies conflicts F from verified orientations having no other possible conflict. Ignore its overload flag. At position i collect all such F containing i. Compute the fewest triangle-free rows covering them by choosing an uncovered F, trying every row containing F and recursing after deleting the demands it covers. Discarding a row whose covered demands are contained in those of another preserves the minimum. Add this number to the internal degree to bound the core degree from below. No limit on the total number of rows is used in this round.

### Exchange and iteration

For x in R let C be its neighbours in A. If C is independent, move x into A. The remaining ten positions padded with an isolate must pass the published exception test. In the first round the extra vertex, if present, still has at most one residual neighbour. If u in C meets all edges of C, exchange u and x. The extra vertex now has at most two residual neighbours. The row of u before the exchange was a triangle-free subset M of R containing x. Try every such M. The replacement at x has neighbourhood M minus x. Its residual must also pass the exception test. We compare only the sorted multiset, over vertices, of sorted lists of neighbour degrees. Failure of this invariant is decisive and agreement proves nothing.

When the isolate option fails, x needs at least two contacts. If no exchange is possible either, it needs at least four, since a triangle-free graph on at most three positions containing an edge has a centre. This raises the lower bound at x. Positions of internal degree below five need no such increase. Reject a lower weight above three or a violation of the neighbouring weight bound even counting only residual neighbours. This leaves 54 codes.

In the second round start with the actual eleven-set and isolated v. Use the first-round signatures for exchanges, since v then has at most one residual neighbour. For the independent option move x into A and put **v itself** in the vacated position. It is isolated there and the new A has twelve vertices, the other first-round situation. Thus both tests are valid. Ten codes remain.

### Several alternative conflicts per orientation

For each of the ten codes cuts.cpp branches on an uncovered triangle, choosing a directed edge whose tail is still free and which creates no red triangle. On success it rebuilds the red graph, checks every internal edge for a monochromatic triangle and records the set of all possible conflicts. A clause requires some row to contain some member of this set. Distinct clauses come from verified choices only. Incomplete orientation search would merely lose constraints.

Use two independent necessary tests. In the first, at i keep clauses whose every alternative contains i. Repeat the minimum row calculation, now covering a clause if the row contains any alternative. Every row has weight at most twelve by the neighbouring bound at its owner. Iterate the resulting lower bounds until stable or impossible. In the second, allow every inclusion-maximal triangle-free row, ignoring weights. A smaller row can be enlarged for this covering relaxation. Convert each clause to the set of rows that satisfy it and remove supersets of retained demands. Try all rows satisfying the first remaining demand, delete satisfied demands and decrement the row budget, starting at eleven. Memoise the uncovered set and remaining budget. No SAT solver is required.

Only 8426485111528648 passes both. The bit for i<j is at j(j−1)/2+i, starting at zero. Positions 8,9,10 have core degree eleven. In the residual at pivot 8 the two nonadjacent-to-8 positions 9 and 10 each have degree at most five, since each shares at least six neighbours with 8 in the old residual. But the new pivot has degree eleven and so its neighbourhood is also an eleven-set of the required kind. It must produce the same sole surviving isomorphism class, which has just one vertex of degree at most five. This proves the claim.

In particular **both the core and ambient low graph have maximum degree at most ten**, since ambient low neighbourhoods are triangle-free in the core.

## Further consequences for order 23

The same proof allows more than one omitted vertex. Starting with a triangle-free A, suppose the complement can be reduced to eleven positions by successively deleting vertices of current degree at most one. For a single exchange, each deleted vertex gains at most one neighbour when put back in reverse order. The orientation extends one vertex at a time, with no new conflicts. For the independent option, pad the smaller residual by an isolate before testing the original catalogue. This gives the first-round conditions unchanged. In particular, when Δ(Q)=9, the only first-round code whose lower weights are all at most one is 8624533838211272. Its exact cover fails even with eleven rows. Thus this peeling is impossible for |A|≤11 in that branch.

If the deletions all have degree zero, the second round works as well. In the independent option use one of the omitted isolates as the eleventh position. In the exchange option the omitted vertices have at most one neighbour each, so the first round applies. For |A|≤11 the exact cover again suffices. After excluding degree eleven the remaining code with three forced elevens is impossible. Consequently a ten-pivot residual has no isolate.

### Excluding a leaf at a ten-pivot

Write A for the ten-link and suppose its twelve-position residual has a leaf l attached to y. Remove l and the pivot. The first round applies to the eleven remaining positions H. Since all degrees are at most ten, only the 21 rows of first10.txt qualify. In these files the first entry is the adjacency code, followed by eleven lower weights in position order.

For each H and each choice of y, use the multiple-conflict test with ten rows. The projection of a row to H has size at most seven because the owner sees the pivot and two other members of A. Its weight is at most ten since the pivot uses two of the neighbouring budget. Add one at y to the internal degree before adding required rows. The contacts of y in A contain an edge by the enlargement theorem. When exchanging y for a centre, l loses y and gains at most one neighbour. The pivot gains just the exchanged vertex. Thus the first-round catalogue restricted to maximum degree ten applies after that exchange. In particular if no such exchange passes, y needs four contacts in addition to l and its H neighbours. The test in leaves.py uses these bounds, sometimes more weakly by accepting a padded deletion. It leaves 24 labelled cases in leaves.txt, where the second field now identifies y.

The last test uses only necessary local information. Put l back at index 11 with initial lower weight zero. Generate candidate rows M on these twelve positions at an A vertex u of degree 8+k. In its link, deleting the pivot and all the pivot's neighbours leaves precisely the row graph. Require the multiset of sorted neighbour-degree lists in this graph to occur for such a deletion in one of the order 8,9,10 link catalogues. The A degree of u is p=7+k−|M|. The size of M is between three and seven, since p≥2 and the independent neighbours of the pivot in this link leave at least four positions by the fork's independent-set bound. Require the weight budgets at u and every row member, counting the pivot's two units at u.

At each i in H test its current lower degree for equality. Embed its internal neighbourhood as an induced subgraph of a catalogue link of that degree, trying all bijections. Its remaining link vertices C represent neighbours in A and span an edge. For each such u the selected row contains i and must agree exactly on i's internal neighbours. The link degree of u at i is at most 4+k by the independent common-neighbour bound at u, and p is at least its number of neighbours in C. A centre of C must pass the exchange test. After the exchange the pivot is pendant. If l has at most one remaining internal neighbour, use the 21 first-round signatures. Otherwise l has two and the original 1,001 signatures suffice by direct extension. In both cases delete l and replace i with the exchanged row owner in H.

Adjacent choices in C must have independent row intersection. Impose the neighbouring weights at i and at row owners counting known adjacent choices, and require every single forced conflict containing i to be covered. A search budget exhaustion accepts that possibility. When all possibilities fail increase the lower degree and repeat. A forced conflict with no available row, a violated budget or degree above ten eliminates a case. All 24 cases were eliminated. This proves minimum residual degree two for every ten-pivot.

### Aggregate bounds

For ambient L-degree counts a,b,f at 8,9,10 let E count cross edges and z=5a+4b+3f−E. The sum of the walks is at most 40a+36b+30f−8z. For an outer vertex with k contacts in L the corrected coverage is at most 5k+8. Use 23 for k≥3 and 10k for k≤1. For k=2 adjacent contacts both are marked, giving at most (3·20+20)/5. For nonadjacent contacts of degrees at most nine the union has size at most 18. If either has degree ten the other must share at least two neighbours by the enlargement bound applied to that ambient inner neighbourhood.

Summing X now gives

    56a+68b+77f ≤ 40a+36b+30f−8z + 5E+352.
    21b+41f+13z ≤ 559.

Thus the even ambient excess lies between 8 and 26, there are 96 through 105 inner edges and 77≤E≤107. The core excess B is also even and lies between 8 and 26. The ambient counts can differ from the core counts.

### Remaining configurations

For a core ten the residual has twelve vertices of degrees 2 through 8. Each residual vertex sees an edge of the pivot link by enlargement. With t link edges, neighbouring weight s and e residual edges,

    e = 12+B/2+t−s,    10≤t≤20,    0≤s≤11,    0≤B−2−s≤24.

In particular 18≤e≤45 using B≥2+s and parity. For any x of residual degree at least seven, the two or three link contacts have a centre. Every corresponding replacement must fail orientation on the new twelve-position graph. Its mask outside x has size at most six. A degree-eight position requires a joint pair as in the previous exchange proof.

For maximum degree nine choose a maximiser as above. Then 35≤e≤43 since b≤14+s and t≤16. The thirteen positions have maximum degree between six and nine. At most one has degree at most one, and deleting such a vertex cannot leave another of degree at most one. Vertices whose link contacts are independent form a clique of at most three, since two nonadjacent such vertices enlarge the link to eleven. A position of residual degree nine has no contacts and hence no other independent extender can coexist with it, since even an adjacent one would give an eleven-set without a triangle.

For the nine branch the exact integer target that contradicts rank at fixed b is

    max e ≤ floor((41b+b²+183)/(2b)).

The uniform target is 34. For a ten of given B,s it suffices to eliminate e≥22+B/2−s, since even the sparsest admissible ten-link has ten edges. These are sufficient targets for the indicated reductions. The proof has not excluded either family.

## Verification and experiments

Run from this directory in the published tree with Lean 4.33.1, GCC C++17, Python 3.10+, Bash, GNU utilities and nauty 2.8.9 geng on PATH.

    bash verify44.sh
    bash sample.sh | diff -u sample.txt -

The first command invokes the published small-degree replay with the supplied eleven-position catalogue, ten-pivot cover, simultaneous tests and link checks. It rebuilds the single-conflict lists and verifies their SHA-256 before the two-round calculation. The manifest columns after each code are eleven lower weights, then distinct orientation clauses, inclusion-minimal clauses, maximal rows of size at least four, reduced row demands, visited cover states, then weight feasibility and cover feasibility. The proof relies on the earlier catalogues and published census. The new finite checks use no SAT solver. Lean checks the stated arithmetic implications only, with the floor of X usable for the natural-number inputs. Neither graph reductions nor census completeness are formalised.

The second command is a size experiment only. Four deterministic shards of 1,048,576 for geng -kD9 13 35:43 are highly uneven. The columns are shard, generated, codes using bits above 63, passing induced link degree signatures, passing numerical tests, passing a possible eight/nine marking and left after a 1,500-node verified head search. The last count includes search timeouts. No partial graph is pruned by custom code. The scanner uses unsigned 128-bit codes for all 78 positions, 13-bit neighbourhood masks, dynamic triangle storage and a base-five signature with leading one and at most nine digits. The maximum index is 3,906,249. The tests use the published order-eight and order-nine links, codegree bounds, the light diamond condition and the maximising inequality. At another nine with residual degree d and h marked nines among its residual neighbours, its own neighbouring nine count is at most h+min(s,9−d). Its link has at least ten edges. These are necessary conditions only. The sample does not estimate a precise full count or certify a single surviving completion.

### Numerical search boundary and replay status

Run the following consistency check to reproduce the remaining arithmetic search domain.

    python3 -B signatures.py | diff -u signatures.csv -

There are 203 numerical tuples for a maximising nine when Δ=9 and 16,654 for an arbitrary ten when Δ=10. They give the core degree populations, B, neighbouring populations, s, t and e in that order after the pivot degree. The ambient bound 21b+41f≤559 also holds for core populations because lowering a degree can only lower this cost. Every eight sees at least two heavier vertices. Otherwise the light positions in its link have internal degree at most one by the diamond lemma, so minimum link degree two would require one position adjacent to all seven others. This is incompatible with the eight-link catalogue. For nines only, the s edges from the pivot to nines use 2s units of nine-degree budget. The CSV applies these necessary conditions, catalogue edge ranges, populations, parity, incidence and the rank bound where applicable. It makes no sufficiency assertion.

The four order-thirteen sample shards total 1,264,021 inputs, 969,727 passing the recorded marking screen and 312,711 retained after the budgeted search. The immediate gap is the absence of a complete exclusion of the residuals in the CSV. Replaying the samples does not fill that gap. In particular no global lower bound of three on residual degrees was assumed.

The working copy used the saved published sources. The Git trees for order67_exchange45, order67_exclude45 and order67_exclude45_overlap were 083b419621375a308883f3b4b2a702f2a8ae4a7b, 01eece5b67b528201cdd7c31e89c47313310aa95 and 9807210b7bac5f3b502d53cb92db17e53e5ce7b8 respectively, matching the publication record. The live branch could not be fetched in this environment. No claim about changes since 7ff10d26 or a remote push is made.

## Subsequent reduction at 36 residual edges

See [the forced-ten argument](Order67Triple36.md) for the updated heavy10 domain. At 36 residual edges the selected ten must have at least five units of neighbouring weight and 19 or 20 link edges. There are 129 remaining numerical profiles at this boundary. The general 44-high case is open.

[The seven-ten reduction](Order67Seven19.md) removes both profiles at 19 link edges with seven residual tens. At 36 residual edges 127 selected-ten profiles remain, including 37 with 19 link edges.

[The extreme-count reduction](Order67EdgeCounts36.md) bounds residual tens at 36 edges to 3–5 when the link has 19 edges and 2–6 when it has 20. This leaves 107 profiles.

[Matching the two extremal pivots](Order67Matched36.md) excludes neighbouring weight five at 36 edges and transfers the restrictions to other choices. For the maximum-weight ten, 36 residual edges now require B ≥ 20 and s ≥ 6. The 86 remaining profiles at this boundary are in domainMatched36.csv.

## Stronger ambient excess bound

[Charging inner eights and disjoint pairs of nines](Order67ChargeEight.md) improves the earlier upper bound of 26 to **24** for both ambient and core excess. It excludes 2,605 numerical rows across the three ten-pivot tables after the 36-edge reduction.

[The three-contact restriction](Order67LightPath.md) applies to arbitrary nonadjacent tens. [Matching all three corners of a triangle](Order67NineLimit.md) also eliminates five numerical profiles when the maximum degree is nine and excludes a triangle-free twelve-set in that branch.
