# Pure contacts at reduced H = 37

This argument uses only the completed, reduced, noncolourable host with inherited labels. In particular the absence of nonempty partial signings, diameter at most two, and the marked rank inequalities are used on the whole host. No result here is formalised in Lean.

Use the [Round 5 restoration proof](../../inactive_recurrence/round5/README.md) through the section on path supply, and [Peeling](../../inactive_recurrence/round5/Peeling.md). The sets are active lows A, inactive lows of number r = 30−a, mixed highs of number m, and pure highs Y. Let C be the complement of Y, of order n = 30+m. Each inactive low has positive marked degree by diameter and each mixed high has marked degree from five to seven by the link constraint. The active degree bound is eight or more in the critical union. In the incoming projection X ≥ 81, so 4(37−m) ≥ 81 and m ≤ 16. In every application of Peeling there are at most 19 positions and at most three with marked degree above seven. Each subset tested lies in C and uses whole-host marked degrees.

For a key and X enumerate m and the marked cut c between 0 and D−e. Use the aggregate placements in [Placement.py](../../inactive_recurrence/round5/Placement.py) with those values. In addition to the joint and separate Peeling bounds these use the mixed cut, degree sums, parity, simple edge capacities and internal Turán bounds. Only the total marked degrees S of inactive lows and T of mixed highs are needed from a passing placement. The active slack u is D−e−c. No test uses a particular cost-minimising population. The price coordinates, in order, are

    e+c, D, X, S, T, u, e+c+S+T, e.

All but the last of these are equalities. The last enters as a lower bound on a column sum after subtracting a constant.

## One contact table

Take [System.table](../../inactive_recurrence/round5/System.py) at H = 37. Use its vertex and contact balances, angle, rank, cap, clipped path costs, private groups and three-zero rules. Omit phi, sh, strict, width and its upper bound, and the global B row. In particular no assumption that all witnesses span A is needed. The n, a, m used in the formulas are those of this same placement. The pure reverse clipping cap at bare degree twelve uses 25 when m = 0, since C then consists of lows. When m > 0 it uses the all-outsider cap 26. Every pure degree b ≥ 10 has at most 17−b low neighbours. Consequently the sum of mixed incidences at a pure type (b,p) is at least its population times max(0,b+p−17). Here p counts neighbours in C.

The [coverage bounds](../../inactive_recurrence/Coverage.md) on A give e+2B_A ≤ K at a = 27,28,29,30 with K = 40,46,50,56 respectively, where B_A counts bare edges inside A. Use the least corresponding bound of [coverage.csv](../../inactive_recurrence/coverage.csv), dropping nonnegative slack and cut terms, rounding down to even. The required minimum internal degree holds on A and the exterior is colourable since every minimal witness is supported on A. For R(v) the bare degree into C,

    Σ_{C minus A} R(v) − Σ_A R(v) ≥ −2B_A ≥ e−K.

This is the final price coordinate. The number of bare edges in C is at most (K−e_min)/2 + 5r + 8m, using active-support minima e_min = 34,18,20,20 from the pinned input and the bound of eight bare edges per mixed high. This cap is used in the private conflict row.

## Improved lost orientations

At a vertex with h positive marked spokes complete its marked link to a maximal triangle-free graph. It remains nonbipartite by signing, and on A no bipartition leaves at most one uncut edge since the link contains a critical one. Every old distance-two pair remains a nonedge. Thus twice the number of edges in this completion is a lower bound on lost marked orientations at the middle, by [Contacts](../../active_contacts/Contacts.md). The degree-two argument there gives at least 2h−4 edges on A and 2h−5 elsewhere in that case. For minimum degree at least three use ⌈3h/2⌉. At h = 11,12,13 one can always use 2h−4 under this minimum-degree assumption. Indeed if there were at most 2h−5 edges the sum of the excesses over degree three would be at most h−10. There are at least ten vertices of degree three. Each must see neighbours whose total excess is at least h−10, since maximality gives diameter two and at most 10 plus that excess can be reached in two steps including the start. Every such vertex must therefore see every vertex of positive excess. At least one of those exists, and its degree is at most h−7, a contradiction.

Use this loss in the angle and cap2 rows by correcting the 3h prepayment. In cap2 it applies to the C-to-C part since every marked edge stays in C.

## Unique contacts and marked-position repairs

At a pure y of degree b let F be its independent neighbourhood. For v in C outside F count a(v) = B′(v)+M′(v), all contacts with F. Diameter gives a(v) ≥ 1. Write L for the number with exactly one and τ for the half clipping loss Σ(a(v)−2)₊. On this same F,

    Σ a(v) ≥ n−p,        L = 2(n−p) − Σ a(v) + τ.

The sum is exactly the sum of h+R over F in C plus the p values over F in Y. This supplies the diam and one rows. The cost variable of System is 2τ.

Use the saturated-root assignment of [MiddleAudit](../../integration/MiddleAudit.md), with the bare-spoke correction from [the H35 proof](../H35/Proof.md). In addition to rank, deduct h for each saturated positive root. The following details are essential to the reimbursement.

At a saturated positive root v a marked position y in its neighbourhood is now allowed one unit instead of two. A bare repair costs the extra unit, and there is no second assignment at that position. Two nonbare assignments at y must come from adjacent users x,z, since otherwise they could replace y together. Their edge is marked through y. Thus there is a second witness w in the neighbourhood of v making a triangle with x,z after removing y. It lies in C and misses y by K₄-freeness. It is isolated in each common graph for v,x and v,z, since each assigned user has only an edge or a two-edge path of nonisolates, all incident to y. If vw is marked, charge half from each of these isolated marked paths. Each user has at most two assignments at that root, so these payments fit the isolated-path losses in rank.

When vw is bare, charge the ordered triple (y,v,w). At this same oriented marked edge y to v there could also be a bare repair at root y via v to a vertex w′ in C. Charge (y,v,w′). The two charges cannot use the same last vertex, because w sees the adjacent pair x,z in the neighbourhood of y and could not be a bare repair there. At most one charge of each kind is possible for the ordered edge. Thus **h min(2,R)** at each positive middle v covers both, including the possibility of two distinct bare continuations. This replaces the earlier allowance h[R>0]. We never charge these isolated paths against the separate angle inequality.

At a pure root y reimburse only the number of actual bare repairs to y at marked positions of saturated positive roots. Such a repair needs y to have exactly one hit into that root's neighbourhood, with that position marked from the root. In reverse the root has precisely one contact into F and that contact is marked. Thus this nonnegative reimbursement is at most L and at most the number of zeros (users with B′=0). There are none if p=0, or if b=12 and there are three zeros, as each then sees two distinct witnesses. At b=12 use the actual zero count in the private group option, and otherwise use the ordinary zero caps. These bounds on the same variable give one and zeroP. No reimbursement is demanded or assumed to be attained.

## Exact price verification

Each class (r,m) has integer vectors. Price signs on lower bounds are nonpositive and equality prices are unrestricted. Let d be the positive part of the greatest column deficit below zero. The total mass of all columns is at most 20,000. There are 67 vertices, at most 435 edges, at most 37 private options, at most 2·37·13² clipping units and at most 37·46 repair units. These visible upper bounds sum to less than 20,000. Consequently the priced right side plus 20000d must be nonnegative. Check this on each candidate tuple using unbounded integers. An X bit passes if one placement passes all prices with the same tuple. Search for prices used numerical optimization only to propose vectors. The stored vectors are the entire certificate and every removal is verified with integer arithmetic. Surviving tuples need not even admit fractional solutions of the full system.
