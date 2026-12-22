# Order 28 requires at least 124 individual edges

Use a K₄-free reduced host of order 67 with maximum degree thirteen, no safe fourteen and 39 highs. Let Q be a noncolourable edge-minimal subgraph of the inherited marked edges with exactly 28 nonisolated vertices. Then **M = e(Q) ≥ 124**. At union size below 133 the omitted-active bound forces every witness on 28 actives to span, so U ≥ 124 there. No assumption on the size of any other witness enters the individual proof.

The proof uses imported computer-assisted lemmas at Round 17 revision `1a9cb153674c52b2dcffd1f548fa3be8e15a7915`. References below are to critical_transfer unless otherwise stated. This proof and its price check are outside Lean. Run `python3 -B Span.py` here with GNU C++17 and assertions enabled. An optional argument gives a directory containing the two historical files seeds and catalogue with their digests fixed in the script.

## Definitions and exterior

Suppose M ≤ 123. All degrees, common neighbours and links used below are in Q. The critical-link cut, minimum degree eight, codegree between two and d−4 at an endpoint of degree d, and labelled small-star tests are those of Round 13 sections 1 and 3. In particular every witness vertex is a low, since its eight marked edges leave at most five bare. The exterior consists of all 39 highs. Its inherited markings are colourable since each high has marked degree at most seven, so cannot belong to a minimal obstruction.

Write w = d−8. For a centre x put H = N(x), d = |H| and s = Σ over H of w. Its neighbourhood is safe in the ambient host since every edge there sits in an ambient triangle and a triangle there would make a K₄. The private-group bounds of round5/Exterior.md apply with 39 exterior vertices, so q = 39−z in that calculation. The common-neighbour improvement at twelve still applies since the centre has at most one exterior contact. Span.py checks the private ceilings on all degree multisets, initially allowing degree thirteen. The caps for d = 8 through 13 are 17,17,17,16,8,0. At eleven after excluding thirteen the cap also pays one additional unit per eleven and two per twelve adjacent to x.

## Forced omissions

For v in H put X = N(v) outside H and x. Prescribing blue inside X fails in Q−v. Otherwise restore v with blue spokes to common neighbours of x,v and red elsewhere. The blue endpoints are independent and x misses X. Take an induced failure minimal outside X. Each surviving unprescribed vertex has a strong link, meaning at least eight positions and at least two uncut edges in every bipartition. This follows by restoring opposite spoke colours on a cut, choosing the orientation to avoid a possible single uncut edge, and applying the seven-position lemma. The unprescribed vertices include x and all retained positions of H.

First d = 13 is impossible. Its neighbours would all have degree eight. Choose v in a largest component of H. Its whole component disappears by unprescribed degree loss. The remainder of H cannot be strong. If the largest component has at least six positions then at most seven remain. Otherwise each component has at most five positions, and a nonbipartite one must be a five-cycle by triangle-freeness. At most one five-cycle remains, giving a cut with at most one uncut edge. Thus x and all H disappear. Here |X| ≤ 5, so round11/Proof.md requires at least 65 edges in the remainder. But at least 104−e(H) ≥ 78 were removed by codegree at most four on the lights. This contradiction also rules out thirteen through M = 133.

Now |X| ≤ 9 for all starts since v has degree at most twelve and at least two common neighbours with x. When x disappears, let Z be the missing positions in H. This includes v and every light (degree eight). A retained position i must have w(i) strictly greater than its number of neighbours in Z, since it also loses x. Closing under this rule gives a lower bound on Z. Every such forced set z must satisfy

    d + 7|z| + Σ over z of w − e(z) ≤ 58,
    27 − |z| − (7 + w(v) − |N(v) ∩ z|) ≥ 11.

For the first inequality count lost edges and use the 65-edge theorem on the graph left after deleting x and z. It contains the failure, is colourable without prescriptions by criticality, and X is triangle-free. For the second enlarge X by all surviving neighbours of v in H, still triangle-free, of size at most eleven, and use the ten-position extension of round3/Local.md as in Round 17. Tentatively dropping another position, closing and violating either inequality forces that position to survive the start.

## Large centres have at most eight light neighbours

SpanLarge.cpp uses the historical admissible links at 10, 11 and 12 before order-specific screens. Enumerate light masks L of size at least nine, containing only positions of link degree ≤ 4. Let B = H minus L, q = |B|, and F consist of positions of link degree above five, hence of degree at least ten. For each v initially drop v then all lights losing a neighbour. If fewer than eight remain, x must go. Collect these starts.

For a possible retained subset U of B put z = H minus U. The first loss inequality charges at least |B ∩ z| + |F ∩ z| in missing weight. A survivor i with c neighbours in z needs at least 1 + max(c,[i in F]) units of weight and c ≤ 3. At degree eleven also charge max(0,c−1) for each such i by the refined cap. Test these necessary bounds against the exterior cap. Each start needs at least one passing U omitting it, so intersect the starts with every passing U. No mask supports all its starts. This upper bound does not require a stronger triangle rank.

## Small centres and reversed labels

SpanSmall.cpp enumerates degree-eight and degree-nine seeds from round3/Seeds.py, retaining every allowed assignment of degrees 9 through 12 to heavy positions and respecting the compulsory large positions. At eight every position is a start. At nine, loss of v leaves exactly eight positions if the centre survives. Check the cut bound on those positions. Among the unprescribed positions any with too many lost neighbours must disappear. Any forced down to degree eight has at most three neighbours in the retained link and at most one such light neighbour there. These are the two-star and diamond restorations of round3/Path19.md, with the centre and tested lights all unprescribed. Their colour changes preserve the prescription. The test only uses these conditions when all eight positions have to remain.

Encode a common-neighbour multiset by h = Σ 16^w on the common positions. A surviving incidence at an eight towards a nine offers this label. If the nine must survive some start it must pass the preceding test in reverse upon losing the eight. Only common positions are then guaranteed unprescribed. All others are protected in this reverse test. A nine needs an offer for each eight, and if every offer demands survival the reverse test must pass. Actual incidence pairs support one another. The order of the seeds is checked.

If a start closes all of H, the same remainder R outside x and H fails the prescription. Hence |X| ≥ 4 by the path lemma through nineteen of round3/Path19.md on the induced subgraph of Q−v. A triangle-free set of at most three prescribes at most one edge or an induced path of length two. Here |R| is 19 or 18. Although Path19 is stated in a 25-vertex cascade, its reduction through eighteen uses the K₄-free extension. In the order-nineteen pivot proof each of the three path vertices has lost v from degree at most twelve, giving the same bound 3·11−4 = 29. The remaining local and side-rule tests are inside the nineteen vertices. We do not use the 25-vertex omission count. No vertex in R is isolated there, since it would have neighbours contained in H and could copy the spokes of x on restoration.

The following common-remainder tests extend those of Rounds 14 and 15. Write C for starts closing all of H. If |C| ≥ d−1 then C contains an edge by strength. A vertex of R of degree at most three can be deleted for every such start by bipartition with all prescribed neighbours on one side. A vertex of degree four can be deleted for some start, since the only obstruction is a four-position path with both endpoints prescribed. Two adjacent starts cannot both see the vertex and a fixed endpoint by K₄-freeness. A vertex of degree below eight can always be deleted when unprescribed.

* With 65 edges no positive-degree deletion is possible. Each deficient vertex must have degree at least five and see all C, hence |C| ≤ 7. For d = 8, |C| = 7, every deficient vertex thus has degree five in R and twelve in Q. Deficit 8·19−130 = 22 requires at least eight, exceeding the weight cap at any start.
* At d = 8, C = H, and 65+B ≤ 68 edges, no vertex of degree 4 through 7 exists. Indeed losing four edges violates the budget, and a vertex of degree at least five cannot see all eight starts. Deficit at least 16 requires three vertices of degree at most three. Each can be deleted successively for every start. Their combined edge loss is at most B. No pair can be adjacent. Otherwise their R degrees sum to at most four, giving at least 2p−12 common positions in H for smaller Q-degree p. This exceeds p−4 for p > 8. At p = 8 equality forces two eights with at least four common positions, also impossible. Consequently the sum of their R degrees is at most three and they miss at most three incidences with H. Each prescription still needs at least four vertices on the remaining sixteen. Therefore Σ |X| over the eight starts is at least 32+24−3 = 53. But it equals 56+s−2e(H), and M−64−s+e(H) ≥ 65 gives s ≤ e(H)−6, impossible.

## Discharging certificate

The excess 2M−224 is at most 22, so the sum of 28w−22 is nonpositive. Each large vertex y (degree ≥ 10) distributes at most its positive amount 28w(y)−22. At each adjacent small root x let m be the number of common large neighbours. Give x the fraction

    3 / (10·(d(y)−m)) + [x is an eight]·7/80.

The first fractions total at most 3/10, since d(y)−m bounds the number of small neighbours of y from above. The second total at most 7/10 by the large-centre test.

Scale by 277200, ten times the least common multiple through twelve. Use the original small amount plus receipts. For each 8–9 edge subtract the signed SpanPrice.txt value for h at its eight and add it at its nine. Transfers cancel exactly. Keep the minimum before these transfers for each root degree and multiset of 8–9 labels. Zero padding is harmless since each edge has common neighbours. At all 26,182 signatures the final amount is strictly positive, with minima 93,322 and 93,324. There is at least one small vertex by the degree sum. This contradicts the nonpositive total.

A separate run adapting the full Round 17 subset-supply generator and subsequent independent simplified generation gave identical sorted signature bytes. The digest and all integer inequalities are checked in Span.py. No optimiser or floating-point decision is needed in replay.
