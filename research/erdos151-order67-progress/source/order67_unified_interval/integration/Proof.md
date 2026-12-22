# Proof and certificate specification

Assume a simple K₄-free host of order 67 with no safe set of size 14. Safety forbids both bare edges and triangles. The projections here concern a noncolourable marked graph **after** the signing and completion argument of [MiddleAudit.md](MiddleAudit.md). The latter also proves the local floor, rank, peeling and small-link inputs. Reduction preserves every minimal witness, including its original vertices and edges, and cannot create a new one. Frozen labels on a deletion remainder are essential. Only the initial reduced graph is assumed to have full marked rank and diameter at most two.

## A consequence of the combined bounds

**Conditional independent-five lemma.** Under the inputs of `--selection`, some five pairwise nonadjacent pure vertices in the reduced graph have bare degrees summing to at least **55**. This already holds before using the last contact table. No assertion about the same vertices in the original host follows.

Write P,B,C,F for the nested sets at bare degrees at least 10,11,12,13. Use their names for sizes in numerical expressions. Then X=P+B+C+F and P≤H. The exact selected rows give

    X ≥ 64,    X ≥ H+27,    B ≥ 12 or X ≥ 67.

All edges on P are bare, so P induces a triangle-free graph. In any such graph 6,9,14 vertices suffice for independent sets of sizes 3,4,5 respectively. For six split at a vertex. For nine, degree ≥4 suffices, degree ≤2 leaves six nonneighbours, and a cubic graph of odd order is impossible. For fourteen, either some degree is ≥5 or a vertex has at least nine nonneighbours.

Suppose the five do not exist. Then B has no independent five, hence B≤13 and every degree inside B is at most four. Thus F≥1 and C≥7 by X−P≥27. Pick a thirteen and a nonadjacent member of C distinct from it. They have at most five common nonneighbours in P outside the pair, since an independent triple there gives weight at least 13+12+30. Consequently P≤2+26+5=33.

Now P≥64−3·13=25 and F≥64−33−2·13=5. Also B≥12, since B≤11 would imply X≤33+33=66 and require X≥67. There is an edge inside F since five independent thirteens would suffice. One endpoint x has a nonneighbour y in F distinct from it, since no third vertex sees both endpoints. The same common-nonneighbour argument gives deg_P(x)≥25−2−13−5=5. Also deg_B(x)≥B−9≥3, since nine nonneighbours there give an independent four extending x. Its neighbourhood in P is independent. Choose the other endpoint of the edge, two further B-neighbours, and two more P-neighbours, obtaining 13+11+11+10+10=55. This contradiction proves the lemma.

[Five.lean](Five.lean) checks the numerical implications with explicit packing hypotheses. The Ramsey arguments and their connection to the input table are mathematical arguments outside Lean.

## Local and global coordinates

A is the support of the **union R** of all minimal noncolourable subgraphs. The supplied critical results give k=deg_R≥8 there, k=0 elsewhere, and |A|=a≥22. The degree cap 13 places A among the lows. In the reduced host positive marked degree is at least five. The row

    [b,h,k,p,q,c,multiplicity]

counts bare and marked degrees, critical degree, bare and marked neighbours in A (q includes k), and bare neighbours in P. All counts are integers. Let α,η,π indicate A, highs and P. The 108 triples expand to 4,666 rows. For pure roots, summing the bare continuations gives the necessary local test L≤8p+24(b−p), where L is the improved doubled floor proved in MiddleAudit. The four exact population balances are

    Σ(αb−p) = Σ(αh−q) = Σ(πb−c) = Σ(αc−πp) = 0.

Set r=67−H−a, E=Σ_A(k−8), e=Σ_A(q−8), D=Σ_A(5−b), T=a+E, w=2b+h and W=Σw. Then E,e are even, 8≤E≤e≤D≤5a. Furthermore e−E is twice the number of extra induced marked edges and D−e is the sum of active degree slack and the number m of crossing marked edges. The variable e never counts extra bare edges.

**Small crossing cuts.** In a reduced graph retain only the marked edges crossing a cut as columns in the triangle-by-edge matrix. Each nonzero row has two ones. Regard it as an edge between those two columns. Every component of the resulting simple graph is nonbipartite by column independence. A triangle would give three pairwise intersecting cut edges, hence three spokes, whose leaves form a triangle, contrary to K₄-freeness. Thus m=0 or m≥5.

At m=5 the column graph is a five-cycle. Traversing it changes one endpoint of the crossing edge per step. If both sides change, they describe closed walks of lengths two and three. Two consecutive changes on the three-step side would put a triangle in the fixed endpoint's link. Thus the five edges form one star. The five crossing columns meet exactly five rows, so removing these rows and columns preserves full column rank. When H=43 and a=24, any remaining marked subgraph on the exterior has maximum degree at most seven. Full rank there would force minimum positive degree five and the small-link inequality of MiddleAudit with no crossing, impossible unless empty. Therefore for m=0 all highs are pure, and for m=5 the centre must be high (a centre in A would leave the exterior cycle). Exactly one high then has h=5. The sparse checker uses both conclusions.

## Contact accounting

Match marked columns injectively to incident triangle rows by full column rank. First remove the disjoint degree-five stars with their five rows each. R is unaffected. Match R inside R using its own rank. All remaining non-R columns vanish in R-only rows, so they retain full rank on the unused rows.

The doubled all-root surplus before clipping is bounded above by Σ[2b(d−1)+h(h−4)−L]. For active starts a bare first edge contributes 2(b−1) at the middle vertex. A marked one has w−1 continuations before triangle closures. Each matched triangle deducts two at each active corner. Charge all three corners of R matches and at least the active endpoints of every other matched edge. A five-star centre has a C₅ link and each of its active neighbours occurs twice among the five triangles. This saves two more per active neighbour. The resulting active surplus upper bound is

    Σ [2(b−1)p + (w−4)k + (w−3−2[h=5])(q−k) − αL].

Here every actually counted nonisolated common neighbour is among the marked continuations. Any overcount only helps the upper bound. Paths to a pure outsider have a bare last edge and so can be clipped exactly.

For x in P the neighbourhood S is independent. For v in A outside S write Bᵥ,Mᵥ for its bare and marked contacts into S. The forward raw amount from v to x is 2(Bᵥ+Mᵥ). The reverse capped amount is 2 min(2,Bᵥ). Put δ=Σ(2−Bᵥ)₊. The half-loss from forward clipping is at least ΣMᵥ−δ. Also ΣMᵥ≥8p(x). Zeros Bᵥ=0 cannot contain an independent (14−b)-set, so their numbers are bounded by z=19,9,3,0 for b=10,11,12,13. These weak bounds follow by splitting at a vertex for R(4,4)≤20 and R(4,3)≤10. The reverse floor gives δ≤2(66−b)−L/2. Users with just one bare contact at a given y in S form an independent family extending S minus y, so at most 14−b such users occur. At an active y charge at most p(y) instead. Thus with J(x)=Σ over y in S∩A of p(y),

    δ ≤ l(x)+J(x),
    l = min(2(66−b)−L/2, (14−b)(b−p)+2z, a−p+z, 2(a−p)).

Summing J gives Σ_A pc. Summing Mᵥ and Bᵥ over these roots gives Σ cq and Σ cp. Consequently each of the next expressions is a separate lower bound on total half-loss, applicable to either surplus. They are never added together as losses.

    Σ_P max(0,8p−l) − Σ_A pc
    Σ cq − Σ_P l − Σ_A pc
    Σ c(q+p) − 2Σ_P(a−p)

The same argument gives Σ cp+Σ_A pc≥Σ_P[2(a−p)−l]. Counting singletons directly also gives 2Σ_P(a−p−z)≤Σ c(p+min(4,p)). For reverse pure demand Σ_P L/2 the simplest supply is Σ c(b−1). Restrict the target to the complement of P, the complement of A, the complement of both, or P. With s=|P| the four respective supplies and maximum corrections for omitted outsiders are

| Supply summed over all vertices | Correction summed over P |
|---|---|
| c(b−c) | 2(s−1−c) |
| c(b−1−p) | 2(a−p) |
| c(b−c−p) | 2(s+a−1−c−p) |
| c(c−1) | 2(67−s−b+c) |

Each correction is twice the number of omitted outsiders. For symbolic s use 43 on positive coefficients and zero on negative ones. All five supplies are checked independently.


## Comparison weights and deletion

After j deletions that reach a good colouring, the two comparisons use the inherited bare edges plus one colour each. Each is triangle-free and its independent sets are safe in the original labelled graph. For either comparison of order n=67−j and degree i at a vertex, deleting its closed neighbourhood removes the sum of its neighbours' degrees. The surviving graph has independence at most twelve. Summing the resulting edge bounds gives Σ f(i)≤0 for

    f(i) = 2(i²+T₁₂(n−1−i))−ni.

The published floors T₁₂ and the separate overlap improvements are listed in the project’s Order67LowerFloors and Order67LowerOverlap under order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/prior/order67_lower. The baseline uses only the published column. For each nonnegative exact slope x/y tested, Σ g(i) ≥ ceil(n min_i(y g(i)+x f(i))/y). First take g=i, round the sum up to even, then add both graphs. Next take g(i)=58i−θ(i), where θ vanishes through nine and then equals 6,16,30,44. Convexity shows that averaging the two inequalities bounds

    Q = 29W − Σ φ(w),    2φ(w)=θ(⌊w/2⌋)+θ(⌈w/2⌉)

from below. The test script checks all splits directly. The symbol Q here denotes a score, distinct from a minimal witness.

Delete a current maximum-weight active vertex, recomputing R on each remainder. Every witness in a remainder was already an original witness. For a nonterminal step the witness of a lost vertex must meet the retained support since two orders of at least 22 exceed the original a≤34. Its cut between lost and retained vertices costs at least eight by the project's critical cut theorem. The lost vertices each have old R-degree ≥8. Hence E drops by at least eight, by adding their nonnegative excesses to the cut (additional edges lost among survivors only improve this). [Cut.lean](Cut.lean) independently proves the incidence identity and stronger estimates for one through ten lost vertices by Turán. For a witness of order q inside R the same count on a−q vertices gives the extra term max(0,8(a−q)−2⌊(a−q)²/3⌋) used in the order list.

After i deletions active debt is at most D+5i. Each step loses at most five bare edges at the deleted vertex. For a run of j deletions the size before step i is at least m+j−1−i with critical order floor m. Excess is at least the chosen floor plus 8(j−1−i). Use exact initial order and excess at i=0. Averaging w≥18−2(5−b)+(k−8) yields u in deletion.py. The initial W exceeds the terminal W by at least 2u per step. The score drop is at least 58u−7(u−8), since φ is zero at active vertices (w≤18), eight marked neighbours are active before deletion, and φ changes by at most seven per weight unit.

The strict option uses TenPrice on each witness. For a proper witness on q vertices, the lost part has size ≤10 at order floor 24. Another witness spans the cut, so E≥E_witness+8. This proves 2E>a at every stage and gives floor 14. The options for order 24 and its boundary invoke the transfer and ambient inputs in the README, including the distinction between 105 and 106 minimum witness edges.

## Optional joint inequalities

* At a=24 the witness spans A. Agent 1 gives at least 106 witness edges. Agent 2 bounds **all** ambient edges there by 108 and the maximum internal degree by ten. Thus 20≤E≤e≤24 even if the union is larger than one witness. The weaker stand-alone boundary switch uses 105. Agent 3's anchor theorem gives p≤4 at b=13, since every active vertex is low.
* For all vertices of marked degree 5,6,7 use Agent 2's projected rank bound (1) in Rank.md. After moving the 5 and 6 adjustments to the left, bound each such crossing count below by the corresponding sum of q. The total number of crossings is at most Σ over h≥8 of h−q. For the second cut take the mixed highs and all inactive lows with h≤9. Apply (4) there. At least (e−E)/2 plus Σ over inactive h≥10 of q noncritical marked edges lie in the complement. Since Σ_A(h−q)=D−e−Σ_A(13−d), this gives the final column of joint.py with inactive charges −40,−32,−8,24,72,100,110,120,130. Both rank inequalities concern the same reduced host.
* Agent 4's PureClipping bounds the effective reverse deficit Σ min(Mᵥ,(2−Bᵥ)₊) by capacity(a,b,p)+J. Its finite maximum in joint.py uses the tighter zero counts 17,8,3,0 and the degree charge at eleven. For each active neighbour y of x, count q(y) rather than just k(y) in Σ Mᵥ. All its marked edges to A end outside the independent S, so this strengthens the same argument. The exceptional unit at b=12,p=3 only needs separate payment when all three q values equal eight, hence all three k values equal eight. Restore 2pc on A to pay J. In the exceptional configuration the three zeros have all thirteen neighbours in A and hence c=0. They pay at least nine units of p together and each serves ≤32 such roots, by counting pairs of bare incidences out of their thirteen neighbours. Restoring 8p only at these potential payers covers the two doubled units per exceptional root since 8·9≥2·32. This is a summed charge. For each pure row enumerate every multiset of p actual q−8 values from 0 through 4, since an active neighbour has b≥1. Five equality prices match those demands with the c incidences at the active endpoints.
* UpperFloor.cpp gives a further lower bound 29·1336−loss on Q using **e**. Its recurrence from Upper32 uses the size and deletion order restrictions, the overlap floors, link tests and strict density. Here a≤34 and the lost part has at most ten vertices. No 32-high inequality from the later sections is imported. With internal degree 8+q₀ and bare degree 5−y, the deleted weight is 18−2y+q₀+t for t further marked neighbours. The extra 58t covers at most 7t in penalty changes, while bare neighbours cost at most 14(5−y). This proves the same shifted cost for the present φ. Independently, if E≤40 use the common-vertex theorem of Collapse.md with R. Some terminating choice has shifted cost including terminal loss at most 546+102y−58q₀≤min(1056,766+58(D−E)), now with q₀=k−8. These strategies bound the same initial score and need not choose the same vertex.
* At H=33, original.py intersects Upper40, Collapse, Triple, SmallSelection and Reinsertion. The starting 1,388 open triples lose 47 at e=40 and 61 at e=30,32. For e≤20 the minimum over the allowed zero-flag choices is used. Intersect with the two order-24 bounds. This leaves 874 triples. The weaker condition for reduction from original H=33 at possibly higher H requires some original triple with the same a, e₀≥e, D₀≥D and original X lower bound at most X. This follows from monotonicity of marked edges on A and of bare degrees. Applying a fixed-count theorem anew at reduced H=33 is legitimate.
* The signed selection table adds Agent 5's Tree loss for **E** and the X,P,B lower bounds of Select.py. The compact input includes all 79,400 rows in the range of our initial cuts, including rejected rows. The contacts option also imports the stated objectives of Agent 4 at each (H,a). These are separate necessary inequalities. The source replays are explicitly listed in the README. A hash check verifies identity of the input, and by itself says nothing about the graph proof.

## Certificate and residual semantics

The baseline columns 0–6 are 1,η,α,critical excess,bare debt,X contribution,π. Columns 7–10 are exact balances. Columns 11–26 are the surplus, clipping, peeling, small-link and pure-demand rows above, all with nonnegative population sums. Columns 27–28 contribute W,Q. Of 607 integer vectors in prices.json each is checked against **every** row for its a. A dot product ≤0 per vertex gives an upper bound zero after summing. Multipliers from column 11 on must be nonnegative, so replacing those sums by their proved lower bounds is safe. The first two vectors give initial ceilings on E and D. The remaining ones bound X or P or reject the parameters outright. Integer division always rounds toward the weaker feasible side.

The 184 vectors in joint.json add a free coefficient for e, a nonnegative one for the adjusted raw surplus, five free matching coefficients and two nonnegative rank coefficients. The maximum over all donor assignments is checked at each pure vertex. Thus there is no floating-point tolerance, search cutoff or reliance on an optimiser in the verifier. The initial ceilings already give E≤58,D≤89. A missing input or violated assertion aborts the replay.

A state is (H,a,E,D). A detailed record fixes a state, one possible greedy run length j and, in joint modes, e. In baseline mode null e covers the even integers E through D (also ≤24 if the boundary applies at a=24). Critical orders listed are only candidates under the size and Turán tests. A record encodes all integer pure histograms n₆,…,n₁₃ of total at most H, with nested suffix sums P,B,C,F subject to its pop10 range, pop11_min, pop12_min and pop13_max and with X=P+B+C+F in the indicated range. All remaining highs are mixed. X≥P+B, X≤P+3B and X≤2B+P+F give the interval refinements. Limits in a CSV are extrema over records, and there can be holes. A row can be killed by a new upper bound X≤X_low−1 on its own parameters. This is a sufficient numeric target. No such bound is assumed.

The explicit JSON profile checker requires an actual population and additionally checks capacity, parity, balances, the crossing gap, reverse demand, deletion paths and the selected price inequalities. It checks a relaxation of the incidence problem. In particular even its acceptance leaves open simultaneous edge assignments, the actual links and triangle rows, minimal noncolourable witnesses, and the absence of safe fourteen-sets. The projection need not admit even one such integer population.

## Final join and transfer

The second projection from inactive_recurrence indexes **induced** excess. Join its reduced table on (H,a,e,D), retaining E and j from the combined projection. In the final JSON lines bit t of defect_mask denotes Δ=r+t for Δ=Σ over inactive lows of (6−b). Bit u of slack_mask denotes active degree slack u and hence m=D−e−u marked crossings. K_range is the outer range of the active boundary quantity of inactive_recurrence/Projection.md, subject to the parity and local restrictions there.

For original H=33 intersect fixed33.csv with the original branch of the inactive table, giving 851 triples. A possible predecessor must have a unchanged, e₀≥e, D₀≥D and X₀≤X. Its m₀ is at least m since marked edges only disappear and A is unchanged. Also Δ₀−r₀≥Δ−r since every retained inactive low can only gain bare degree and every lost term 5−b is nonnegative. For each predecessor triple take the maximum possible m₀ and Δ₀−r₀, and the minimum X₀. Drop a box only when another is at least as permissive in all three coordinates. For a reduced record retain each slack u with the union of defect masks passing at least one such box and the test X₀_min≤X_high. These are the entries of from33_possible. An empty map excludes that record as an image of H=33 only. The X interval displayed is still the unconditional interval for that **reduced record under the chosen options**. No claim of joint attainability of the extreme values is intended.
