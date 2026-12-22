# Restoring every pure neighbourhood in one host

These inequalities concern the completed reduced host. Keep the contact notation of [Contact.md](Contact.md), in particular C = A ∪ inactive lows ∪ mixed highs, n = 30+m and |Y| = 37−m. A pure vertex y has degree d, independent neighbourhood F and p neighbours in C. Put t=d−p and let pₐ count contacts with A. Use degrees and edge labels from the host unless a restriction is specified.

## The common width

Let g be any integer at least the threshold in [Path.py](Path.py). The deletion argument in the [proof note](README.md) allows at most (g−pₐ)₊ additional live deletions after removing y and F. This statement uses the live order of the chosen vertices, even when several neighbours of F cease to be active. Choose maximum current weight each time. Every live witness has strictly more than four times its order in edges. Thus the maximum weight is at least nine.

The two comparison graphs on the remainder have independence number at most twelve. An independent set is safe and y can be adjoined to it. Their combined degree sum is the remaining width. Use the imported overlap floors in [deletion_rows.py](../../active_contacts/deletion_rows.py). On deleting y and F exactly twice the sum of w on F is lost, as F is independent and contains all neighbours of y. Consequently

    W − 2 Σ_F w ≥ L(d,pₐ),
    L(d,q) = min { 4 F₁₂(66−d−i) + 18i : 0 ≤ i ≤ (g−q)₊ }.

At each nonactive positive contact reimburse the maximum of the ceilings of (L(d,p)−L(d,p−j))/j over 1 ≤ j ≤ min(p,r+m), or zero for an empty range. This covers the saving for the actual j. Sum over every y in Y. The left starts with |Y|W. Each C-to-Y incidence pays twice the C weight less any reimbursement. A pure edge of degrees d and u pays 4(d+u). This proves the joint row using the *actual* W. The separate Individual prices also sum the same inequalities by type (d,p), replacing W by the bucket upper bound supplied with the price. A price is applied only if that bound covers the placement at the tested X.

When g=1 the Individual system also uses the single-deletion inequality phi in [Round 5](../../inactive_recurrence/round5/README.md). Every active deletion is terminal. For each target of weight w the basic charge is (a−[active])φ₁(w). Add φ₁(w−1)−φ₁(w) for eight marked hits per active target. Count every active-to-pure bare hit with φ₁(w−2)−φ₁(w). For every remaining bare hit from A add 100, the minimum of this difference at 2 ≤ w ≤ 21. Here φ₁ is the comparison function in deletion_rows, distinct from the score penalty. The phi row is the negative of this charge.

## One private group table

Use the [restoration bounds](../../inactive_recurrence/round5/High.md) and [Round 5 refinements](../../inactive_recurrence/round5/README.md) on **all** C users outside F. The insertion proofs need only no safe fourteen, K₄-freeness and the definitions of marked and bare. The zero caps for d=10,11,12,13 are 17,8,3,0. A zero has no bare contact in F. A single has exactly one. Each group of singles at one anchor is independent and has size at most 14−d. At d=11,12 use the following data together.

* Let z count zeros and i,j count singles at pure and positive anchors. Then i ≤ (14−d)t, j ≤ (14−d)p, z+i+j ≤ n−p. A zero needs a positive anchor by diameter. The clipped bare deficit is l=2z+i+j. Hence total bare contacts are at least 2(n−p)−l and twice the clipping cost at y in the half-loss convention is at least twice the marked hits minus 2l. Also j ≤ Σ min(14−d,R) on positive anchors.
* Put k=(i−t)₊+(j−p)₊. At twelve there are at least k doubles. Each zero pair, zero versus double and pair of doubles needs a conflict, so the requirement is at least binom(z+k,2). At eleven put K=(z−3)₊k. The required conflict count is at least binom(z,2)−floor(z²/3)+K+[(i−2t)₊+(j−2p)₊](ceil(k/2)−1)₊ by the double/triple argument in High. A conflict is a bare pair or a pair forming a triangle at an anchor. The total capacity is B+Σ(Lᵥ−Rᵥ) over positive anchors, where B bounds bare edges in C and Lᵥ is the number of edges in the marked link. The Rᵥ bare edges touching each anchor cannot be conflicts.
* Zero-to-group conflicts require at least zk at twelve or K at eleven. Their capacity is B+(13−d)(Σhᵥ−z), since each zero uses a marked hit and each marked incidence of a single witnesses at most 13−d such conflicts. The three-zero rules lose, z3, zero and zeroH are those of Round 5. A triangle of zeros needs three distinct anchors. Each zero then has at most 9−k pure neighbours. The sum of their marked degrees is at least 2k+15. Eligibility is charged at most |Y|−(b−R) times per vertex. Options are discarded only for a fixed z, with weakly greater deficit l, weakly smaller j, conflict cost and k in the retained option. All dependent demands weaken in that direction.

Two additional charges are useful.

1. At twelve every zero has h+R ≥ k+z+1. It sees all z−1 other zeros and a member of each of k doubles, all in C outside F. It also sees a position in F by diameter, necessarily marked. The resulting count is at least k+z, and with two such positions at least k+z+1. With only one, every marked conflict above uses this position. It witnesses at most h−3 of them, since its neighbours in the zero's marked link form an independent set of a triangle-free nonbipartite graph of order h. Indeed the complement of an independent set of size h−2 has just two vertices, and a shortest odd cycle already requires three outside. Thus h+R ≥ k+z+2 in this case. Sum the weaker k+z+1 demand for every threshold 8 through 13, with the same |Y|−(b−R) occurrence limit. This is fund.
2. A marked-position reimbursement at y in the incidence inequality of Contact requires a user with just one contact, marked. For each positive anchor there are at most 14−d such users, since all of them together with the other anchors are safe. They lie in the anchor's safe neighbourhood and have no other contacts into F. This bounds zeroP by (14−d)p as well as by the zero count. With three zeros at twelve each already needs two anchors.

## The same links pay for conflicts and path losses

Every positive link is triangle-free with no bipartite component by column independence. Hence h ≤ Lᵥ ≤ floor((h−1)²/4)+1. For the upper bound, take a shortest odd cycle of length 2s+1. Every other vertex sees at most two of it, since two consecutive neighbours around its own neighbour set at odd gap would otherwise give a shorter odd cycle. Apply Mantel outside and maximise at s=2. At an active vertex also Lᵥ ≥ 10. Indeed a critical sublink has minimum degree two and deleting any one edge cannot make it bipartite. For order eight, fewer than ten edges would give an eight-cycle, two cycles joined by a path or vertex, or three internally disjoint paths between two ends. Two odd cycles sharing at most one vertex need at least nine vertices. In the three-path case one edge hits all odd cycles. For larger sublinks minimum degree two gives the result at order ten or higher, and order nine with nine edges would just be a cycle. At these small orders the critical sublink is connected since every component is nonbipartite and needs at least five vertices.

Charge the maximum of 2Lᵥ and the orientation loss proved in Contact. The global sum of 2Lᵥ−3h is nonnegative by triangle rank. At each positive type match the sum of Lᵥ on the pure incidences to (b−R)Lᵥ on the vertices. Only interval endpoints and the integral kink of the maximum are needed on vertex columns by linear interpolation. Incidence columns need only endpoints. The split preserves total mass. The same 20,000 bound and integer price audit as in Contact therefore apply.

The files Stars.json.gz, Individual.json.gz, Endpoint.json.gz and T11.json.gz are lists of integer dual vectors grouped by (r,m,g,B) with the extra final width cap for Individual and Endpoint. The [two-price extension](T11.md) uses the same table. Numerical searches are unnecessary for replay. Each application has the same fixed positive degree sums, active cut, slack and X. All relaxed solutions are left undecided.

## Split prices and rounding

Use the two vertex classes from [T11.md](T11.md). Write u=D−e−c. The positive part W_C satisfies

    W_C ≤ 540 − D − u − |S−8r| + 26m − T.

This adds the exact active contribution, the smaller of 10r+S and 26r−S for inactive lows, and the mixed high ceiling. Adding 18(37−m)+2X yields the total width bound. Also W ≡ e+c+S+T modulo four, because internal active marked degree contributes 8a+e, the crossing incidences on A add c and each bare edge contributes four. Round down to this residue before consulting a total-width cap. In particular, for the two boundary records at E=30 and a=30 formerly reaching Endpoint, D=e=30 forces c=u=0, and the exterior has only pure vertices. Here X=98 gives W ≤ 1372 and W ≡ 2 modulo four. The Endpoint certificate uses W ≤ 1370, g=2 and B=15. After accounting for every column deficit the integer right side is −54,331,389,204. Both j values fail this test independently. In the revised run Individual already removes them.

Split prices use (r,m,g,B,U*,S,T,V), with U* and V upper bounds on W and W_C. These are used only at g=1 for a ≥ 29, E ≤ 28. If the inactive low or mixed high is unique, restrict its marked degree at both ends of the contact table to its degree sum. For each pure type separately sum the two-price comparisons. The starting allowance per centre at prices A ≥ B′ is B′U*+(A−B′)V. Deduct exactly the same incidence losses and thresholds as in T11. The joint inequality is still required.

The direct bit check tests each upper bound in its own residue class. The other implementation masks the part above a price's width cap before filtering and puts that part back. In both versions the B parameter must cover at least floor((K−e)/2)+5r+8m. All classes use only integer arithmetic in verification.


## Final width certificates

Tight.json.gz uses precisely the Split format and inequalities, with 40 further parameter groups. At a=29, E=e=24, D=29 and X=99 the sole remaining placement has c=S=5, u=m=T=0. In particular the inactive low is the entire marked exterior. The positive width cap is V=540−29−3=508 and the total cap before rounding is 508+666+198=1372. Its required residue is 34 modulo four, so W ≤ 1370. The bare cap is (50−24)/2+5=18. A single live deletion suffices since a proper witness needs at least 133 union edges. For the group (1,0,1,18,1370,5,0,508) the integer price on the constant and eight coordinates (1,29,29,99,5,0,0,34,24) yields **−58,444,812,246** after including the entire column-deficit allowance. This contradicts the necessary nonnegative bound. The test uses I and the hitting threshold, so the same contradiction applies at E=22 when the other parameters agree.

## Omissions and critical neighbour costs

Use Omit.json.gz only for a=30, g=1, m≤2 and 22≤E≤e≤28. In this range every minimal witness spans, and the comparison after **any** active deletion is terminal. This file uses the same groups as Tight, with three further rows. All arguments below refer to the same placement.

### Counting actual closures

In the positive-root repair inequality inc from [Contact](Contact.md), each triangle costs six oriented walks. The vertex sum of 2L is exactly six times the triangle count. Thus one may subtract 2L in place of 3h at each positive middle, still allowing both bare continuations and the same isolated-path payments. An isolated path goes to an outsider and a triangle closure goes to a neighbour, so these losses are disjoint. Equivalently the new row inc2 is inc minus the sum of 2L−3h. This argument does not deduct the stronger angle loss in that row.

### Local supply at one positive root

Fix a positive root of degrees b,h and internal bare count R. Put k=8 on A, zero otherwise. Its pure neighbours of degrees d contribute at most 2(d−1) each to the doubled contact floor of [MiddleAudit](../../integration/MiddleAudit.md). A bare continuation at a bare first edge costs two units. The R internal bare neighbours therefore supply at most 8R+6 min(m,R), since their bare degrees are at most five on A and eight on mixed highs. A marked first edge through a vertex of width w supplies at most w−1 before triangle closures. This gives at most 17h+3 min(m,h−k), since at least k of the neighbours are lows, with width at most 18, and mixed highs have width at most 21. Remove 2L for the triangles through the root. Rank or repair savings are not needed in this local estimate.

At active roots the supply is smaller still. Fix one spanning Q. A marked neighbour in Q of Q-degree d' has width at most 26−d' and costs at least d'−8 from the allowance 17. At a root of Q-degree eight the sum of d'−8 over Q-neighbours is at least **four**, and at degree nine at least **one**. Indeed over all 6591 [seeds](../../critical_transfer/round3/Cascade.md) take the minimum of the number of heavy neighbours plus the number of mandatory large neighbours at each degree. The latter are contained in the former. The shell replay computes these minima directly from the hash-checked catalogue. Hence at marked degree h=8 deduct four, at h=9 deduct one even if Q-degree is eight. At greater h deduct zero. These are extra constraints on the host, independent of which spanning Q was fixed.

For each positive type sum the resulting upper bounds minus the doubled floor, using the exact pure-slot degrees. This is local. The vertex contributions are affine in L, so the original interpolation remains valid.

### A common omission estimate including mixed highs

Write ρ for marked triangles minus marked edges in the whole host. By column independence ρ≥0, and 6ρ is the sum of 2L−3h. All marked edges lie in C and number 120+(e+c+T)/2, checked at most 146. At pure y let F=N(y) and let J_y be the slack of its width inequality above including the nonactive reimbursement. In particular J_y≥0. Then

    5 J_y + 2ρ ≥ 2 Σ_{v in F∩A} (Lᵥ−hᵥ).

If F misses A the right side vanishes. Otherwise deleting y and F leaves a colourable marked restriction, and the width baseline is the direct comparison with independence number at most twelve. Any reimbursement weakens that baseline. Since F is independent, the remaining marked edges minus triangles equal −ρ plus the sum of L−h over F∩C. Mixed contributions are nonnegative. By the [simultaneous omission lemma](../../inactive_recurrence/round5/README.md) under the 146-edge cap, at least one fifth of the positive part of this difference may be omitted in the two comparisons together. The proof uses the triangle-free conflict graph of never-minority edges in [Omit](../../simultaneous_selection/transition/Omit.md). Each omission raises the necessary width by two. This proves the inequality without requiring a common colouring for distinct roots.

Sum the displayed inequalities over Y and multiply by three. The resulting row is 15 times joint, plus |Y| times the sum of 2L−3h, less six times the sum on A of (b−R)(L−h). This proves omit. It allows mixed highs without treating them as active, even when their own link contribution is positive.
