# Cap-14 scalar contact research at c20e0954a4

This note records the initial repair estimates, the transfer formulation and its limitations. For the subsequent Lean proof see [the direct argument](Cap14Research/README.md). It proves the scalar estimate on every nonempty active support using two contact sums and, for small supports, a fixed-size comparison. The separate proof of colourability uses a width argument. The later [budget obstruction](GeneralContactBudget.lean) and [transfer equivalence](GeneralContactComponents.lean) are both checked in Lean. In particular the old total budget is impossible at the literal cap for n≥85. The earlier conditional band theorem remains unchanged. The graph examples below test weaker intermediate claims.

## Host hypotheses

Write C for the safe-set cap, A for the actual witness-support union, I for its complement, and d(v), b(v), m(v) for ambient ordinary, bare and marked degrees. Set C=14. In a K4-free host every neighbourhood is safe, so d<=14. By the existing witness minimum-degree result, v in A has m>=8 and b<=6. These steps do not use the witness order or excess floors. The relevant lemmas are graphSafe_neighbourhood, graphDegree_le_of_cap and graphDegree_split in GeneralContactEstimates.lean and active_degree_J and active_not_high_of_cap in GeneralLower.lean.

Marked noncolourability is already implied by graphCap G (safeSetCap n) when safeSetCap n=14. GeneralColourability.lean's not_colourable_of_cap uses a triangle-free comparison graph, an independent set of size H(n), and comparisonGraph_indep_safe. The equality safeSetCap n=14 implies H(n)=15, so the positivity side condition holds. The distinction from the literal host bound graphCap G 14 is made precise in [GeneralCap14Literal.lean](GeneralCap14Literal.lean). Completion is available on the reduced host. GeneralNoObstruction.lean's reduction_exists returns a K4-free, capped, noncolourable host with Complete and NoSigning. The gap-fill stage in order67_lean/reduction/Stages.lean preserves all triangles and the marked graph, hence the witness family. This suffices to work on a completed host. It does not establish the scalar inequality for the original host by monotonicity. For a new bare edge, each active endpoint contributes -18 to the change in demand, while each inactive endpoint contributes +28 if its degree before the addition was at least 10 and zero otherwise.

Completion gives the independent check n-1 <= sum_{y in N(v)} d(y) <= 14*d(v), by counting neighbours and length-two walks from v. Thus d>=6 at n=85 and d>=7 for 86<=n<=97. The first inequality does not give a lower bound on bare degree at a non-pure inactive vertex. In particular, inactivity means absence from every witness support, while purity means absence of all ambient marked edges.

## Direct incidence and cap arguments

The exact demand P=28X+18D has the equivalent form

    P = 112*n - sum_{v in A} (4+18*b(v))
              - 28*sum_{v in I} min(4,14-d(v)).

This follows by expanding the definitions in GeneralContactEstimates.lean: each active contribution is 18*(6-b), and each inactive contribution is 28*max(0,d-10). The direct target is therefore a lower bound of 112*n-(n+1)*(n-27) on the two subtracted sums. This minimum is 4532 at n=85 and 4004 at n=97. They are 112*n minus the actual target, with no comparison input. The available degree and marked-degree bounds alone do not give the needed joint bare-incidence and degree-deficit estimate.

A cap-based extension lemma valid below tight degree is as follows. Fix v and an independent set T of ambient outsiders of v. For each x in T let B_x be its bare neighbours in N(v), and take a vertex cover K_x of the graph induced on N(x) intersect N(v). Then

    |T| <= 14-d(v) + |union_{x in T} (B_x union K_x)|.

Delete that union from N(v) and add T. There is no bare edge to an added vertex, no triangle with a single added vertex (a cover vertex would have been deleted), and no edge between added vertices. Thus the resulting set is safe. This also gives the bound with the sum of the individual blocker sizes in place of their union. The proof uses only the ambient edge labels, K4-freeness and the safe-set cap. A useful quantitative next lemma would bound the possible simultaneous overlap of these blockers and the degrees of the active and inactive vertices that supply them.

For d(v)=C there is a more precise, cap-independent version of the order-67 row/column argument. Let x be an outsider and put B=|B_x| and U equal to the number of nonisolated vertices in G[N(x) intersect N(v)]. Thus c=2B+U is the existing graphContactCost. The additional weight needed to reach 4 from min(4,c) is at most the sum of repair weights at x. A repair at y means x can be added to N(v) minus y, with weight 2 if xy is bare and 1 otherwise.

* If c>=4 there is no shortfall. If c=0, the singleton extension contradicts the cap. The value 1 is impossible because U is either zero or at least two.
* For c=2 with B=1, the bare anchor is a weight-2 repair. For c=2 with B=0, the common link has one edge and either endpoint is a weight-1 repair.
* For c=3, B=0 and the nonisolated common link is a path on three vertices, because it is triangle-free. Its middle vertex is a weight-1 repair.

Distinct outsiders repairing the same anchor y must be adjacent. Otherwise adding both to N(v) minus y yields a safe set of size C+1. Thus if one repair edge xy is bare it is the only repair at y, since a second would create a triangle through xy. With no bare repair, at most two repairs can be adjacent to y and pairwise adjacent, by K4-freeness. Summing first over outsiders and then over columns gives

    sum_outsiders min(4,graphContactCost(v,x)) >= 4*(n-1-C) - 2*C.

This is 4*n-88 at cap 14, and recovers 186 at n=67, C=13. No completion, retained links or signing is used. The count of a common-link vertex of positive degree is crucial: it is not the number of common neighbours. A Lean implementation can start from graphSafe_fit, graphPairAdj and graphWeightAt_nonneg in GeneralContactEstimates.lean, with the size-two/size-three common-link classifications isolated as finite graph lemmas. The bound pays the full demand at each degree-14 root without transfers (at most 112 versus at least 252). Its direction is a lower bound on supply.

## Audit of the transfer route

For fixed supplies S_v=graphContactFloorSum(v)+graphContactFuelSum(v) and demands P_v as above, the local inequalities with unordered bare-edge transfers exist exactly when sum_C P_v<=sum_C S_v for every bare connected component C. The definition in ContactSources allows pair sums <=0. Summing in a component proves necessity even with this inequality. For sufficiency root a spanning tree of each component. With signed residual r_v=P_v-S_v, put q(child,parent)=sum of the residuals in the child's subtree, and q(parent,child)=-q(child,parent). All other charges are zero. Each nonroot receives net r_v. The root receives r_root-sum_C r_v>=r_root. This is an integral construction without flow capacity assumptions.

A useful component-local lower bound is

    sum_{v in C} S_v >= 2*sum_{y in C} b(y)*(b(y)-1).

Each ordered pair of distinct bare neighbours of y is a nonadjacent pair in C, and contributes two to its cost. Multiplicity of middle vertices is counted by graphContactB. For example, this alone pays the component if all its active vertices have b>=5 and all its inactive vertices have b>=9. The general case must handle low-bare-degree vertices, including singleton bare components. Their demand cannot be routed to a different component.

The separate global budget is a bound on the *unclipped* contact total, since min(4,c)+max(0,c-4)=c. In fact, for every graph,

    sum_v S_v = 2*sum_v b(v)*(d(v)-1) + sum_v sum_{x outsider of v} U(v,x).

The bare term counts ordered two-edge walks with one specified edge bare. Their endpoints cannot be adjacent. In a K4-free graph the second term counts, for each middle vertex y, ordered pairs of distinct vertices with a common neighbour in G[N(y)]. The endpoints are nonadjacent by K4-freeness, and each pair is counted once per y regardless of how many common neighbours they have in the link. In Lean, use graphContactCost_eq_lambda2_add_fuel and sum_contactB_eq_sum_neighbourBare, with a new double-counting lemma for U if the link form is needed.

In particular ContactSources would imply that the number of degree-14 vertices is at most floor((n+1)*(n-27)/(4*n-88)): at most 19 at order 85 and 22 at order 97. This necessary restriction follows before solving any transfer problem. The direct scalar formulation does not need this upper bound on raw cost. I did not establish a component estimate covering the low-bare-degree regime or an aggregate raw-cost upper bound from the reduced-host assumptions. Complete and retained links are not needed in the summation once ContactSources exists.

## Legacy order-67 audit

The matching numeric inequality 26*X+17*D<=2856 in order67_lean/master/ExcessDebt34.lean is Spend34.excess_debt. It requires highCount=34, Facts, NoSigning, Complete, Spend34.Exterior, PureRows, RootBound and width<=1382. In Spend34.lean, Exterior asserts support size 33, every inactive vertex pure, no crossing marks and equality of J with the entire marked graph. The argument specializes row coverage to a high/active partition, uses Spend34.vertex and term_total, and cancels pair terms from CapPrice34.lean's fixed rows. The bounded-width and partition inputs do real work. Neither completion alone nor replacing 13 by 14 in that certificate supplies either input.

Transfer cancellation, the graph-level contact double counts, safe-neighbourhood and repair bounds transfer at a variable cap. The historic pure-root identities in HistoricContacts.lean already have parametric counterparts graphHistoric_raw and graphHistoric_clip. Their purity hypothesis stays explicit. FuelTight.lean's full-column conclusion uses tight *supply* (basic<=186), in addition to tight degree, and its clean-support conclusion uses a retained-link raw-supply equality. ContactBounds.lean's physical_floor and pure_floors involve fixed-degree and order tables. They are distinct from an upper bound on global *unclipped* supply. The fixed cap-13 floors, row coverage and price coefficients, and high-count-34 width restriction have not been ported.

## Graph checks and the original target

Run python ProbeCap14ScalarContact.py. The executable checks triangle-freeness, degree cap, completion, the displayed independent sets and contact counts directly from constructed adjacency sets.

* K(14,14) has literal safe-set cap 14 and is complete in the diameter-two sense. No tight root has a repair: removing a single anchor still leaves thirteen bare conflicts with every outsider. It refutes full columns from tight degree, K4-freeness, completion and a literal safe-set cap alone. It has order 28 and is colourable.
* At order 97, double the vertices of the explicitly specified 50-vertex graph and omit three second copies. The resulting triangle-free complete host has degree counts 1,36,60 at degrees 12,13,14. The real active set is empty. Its exact raw supply is 33336 and the scalar demand is 9800, both above 6860. It has an independent set of size 20, so it fails the required safe-set cap. It refutes using a maximum-degree bound in place of the safe-set bound, even with completion. It gives no graph with all relevant host assumptions.

The obstruction at the initial checkpoint was a cap-driven upper bound on the actual weighted demand of the witness support and its complement. The direct incidence identity and extension inequality isolate it without imposing a global upper bound on raw contact. The transfer approach additionally needs such a budget and component coverage. Numerical headroom from tighter endpoint pricing was not used, and the witness floors and ambient-order range were left untouched. The results of this initial investigation consist of this note and an executable graph replay. See the [later proof](GeneralCap14SmallScalar.lean) for the Lean resolution.

### Active bare-incidence formulation

Let I be the number of inactive vertices and B the sum of ambient bare
degrees over the actual active set. Expanding D gives D=6*(n-I)-B. The
contact premise is exactly

    18*B >= 108*(n-I) + 28*X - (n+1)*(n-27).

This is the direct target for extension bounds. At n=85, I=0 the
right side is 4192, so B>=233. Every vertex is active in this case,
so B counts each bare edge twice and at least 117 bare edges are
needed. When I>0, an active-inactive bare edge contributes once
and an active-active bare edge twice. The arithmetic headroom
reported separately has not been used to weaken this threshold.
In fact `active_bare_lower` subsequently ruled out all-active hosts
at n≥85 and `bare_target_of_witness` gave 68 extra units at n=85
for every nonempty support.
