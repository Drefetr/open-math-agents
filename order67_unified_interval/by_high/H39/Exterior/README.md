# Reduced H = 39 forces at most 126 induced marked edges

**Host theorem.** Under the [reduced order-67 hypotheses and prior H39 ledger](../README.md) through the exclusions of 124 and 125, the 28 active lows induce at most **126 marked edges**. This covers all placements at I = 127, 128 or 129, including those still permitting a 126-edge individual witness. The three ledger IDs H39-Y127, H39-Y128 and H39-Y129 use the same six integer certificates. This argument is computer-assisted outside Lean.

Run `python3 -B Exterior/Verify.py CACHE` from H39 with the usual hash-checked seeds in CACHE. The main replay includes this check. The only optional flag `--emit` regenerates [Bounds.csv](Bounds.csv). No numerical solver is needed.

## Hypotheses and intake

Use the completed K₄-free host on 67 vertices with degree at most thirteen, diameter at most two, no safe fourteen and no nonempty partial signing giving both signs to every touched triangle. A safe set contains no bare edge and no triangle. Marked edges retain their original labels under every deletion. The 39 high vertices have bare degree at least six. By the previous steps all 28 remaining vertices are active lows, and **every** minimal witness Q spans them. Thus deleting any one active permits a good colouring on all the remaining marked edges. We use the individual minimum degree eight and the existence of a degree at least nine since M ≥ 126 > 4·28. This proof does not use a 127-edge witness floor.

Use the [pinned 1,394-pair checkpoint](../Through125.csv) with SHA-256 `61ab5e33195567ef3d20b03f2320906415da971a8ddf0dfa0fd4aa4758fc0dbe`. The induced excess e = 2I−224 ranges over 28,30,32,34. This test applies to the last three values. The 1,116 affected record/X pairs project to 414 distinct (e,D,X) triples. Of those pairs 414 have U = 126. When the individual witness floor is raised first, exactly 702 pairs remain for this test.

Let m count mixed highs, with total marked degree T, and let C consist of them and the active set A. Write n = 28+m and let Y be the 39−m pure highs. For each vertex let b,h be bare and marked degrees, w = 2b+h and W = Σw counting both ends of each edge. Positive marked vertices are precisely C. Each marked link there is triangle-free without bipartite components by signing, so h≥5 and a mixed high has b≤8. At v in C let R count its bare neighbours in C. Its b−R remaining bare neighbours are pure. A pure type (d,p) has degree d and p neighbours in C. The pure excess X sums (d−9)₊.

As in [H39-P](../Prices.md), let c be the marked cut of A and u = D−e−c be total active degree slack. The verifier enumerates all possible internal bare counts B_A on A under [Hall](../Hall.md), giving 2B_A ≤ 44−e ≤ 14. It enumerates c from zero to D−e, with m=0 when c=0 and 3m+2≤c≤7m otherwise. It independently constructs the mixed degree multisets of H39-P, imposing T−c≤m(m−1), even parity and T+c≥10m with the equality restriction there. This is an outer enumeration and even permits T<c. The [five-anchor test](../Weight28.md) is applied to K = 140−D+c−2B_A. The least surviving B_A for each (e,D,u,c,m) suffices for H39-P because every price has nonnegative bare coefficient. Each use is cross-checked by [PriceAudit.py](../PriceAudit.py). All surviving T are carried forward even for repeated choices of other parameters.

The width on C, denoted V, and the full width satisfy

    V ≤ 504−D−u+26m−T,
    W ≤ 1206−D−u+8m−T+2X,       W ≡ e+c+T (mod 4).

Indeed the active contribution is 504−D−u and the pure contribution is at most 18|Y|+2X. The marked degree sum is 224+e+c+T and each bare edge contributes four. Independently round the ordinary degree sum cap 13(28+m)−u+9|Y|+X down to even and subtract the marked sum from twice that result. This gives the same W cap. For each m use the largest caps separately. The parameter U of [Incidence.py](Incidence.py) is this width cap, unrelated to the union edge count.

Let B₀ be the number of bare edges within C. The initial bound B on B₀ is 7+8m, counting the bare edges in A and at most eight additional edges per mixed high. There are 978 distinct projected placements (e,D,X,m,c,T,Wcap) after the preceding tests.

| m | I = 127 | I = 128 | I = 129 | W cap | V cap | Successive B caps |
|---:|---:|---:|---:|---:|---:|---|
| 0 | 114 | 78 | 47 | 1406 | 474 | 7 → 2 → −1 |
| 1 | 195 | 117 | 47 | 1392 | 490 | 15 → −7 |
| 2 | 186 | 65 | 6 | 1382 | 506 | 23 → −8 |
| 3 | 100 | 11 | 0 | 1376 | 522 | 31 → −10 |
| 4 | 11 | 1 | 0 | 1370 | 538 | 39 → −89 |

## Transfer of the common incidence system

We adapt the [H38 spanning host argument](../../H38/spanning/README.md) from revision `d999555` with H=39, no inactive vertices and n=28+m throughout. Only its general inequalities enter. In particular the placement list, caps and prices above are recomputed. We spell out the transfer to make clear where the order, critical degrees and exterior count matter.

Use [System](../../../inactive_recurrence/round5/README.md) for the common vertex and edge balances, raw path bounds and clipping. The columns count vertices by their types (class,b,h,R) on C and (d,p) on Y, incidences from C to Y by both types and edges in Y by their unordered endpoint types. Exhaust every slot on both sides and count both ends on the diagonal. Match active sums of h−8, 5−b and 13−b−h to e+c, D and u respectively. Match the mixed sum of h to T, total marked degree less 224 to e+c+T and pure excess to X. The class tags A and M distinguish active and mixed vertices. The table's e row counts e+c. Its B row sums −R over C, hence equals −2B₀.

For each vertex of C let L be the number of edges in its marked link. Use h ≤ L ≤ ⌊(h−1)²/4⌋+1 and L≥10 on A by [Stars](../../H37/Stars.md), since an active link contains a critical one. Match the sum of L across the pure incidences of each positive type to the sum of (b−R)L on its vertices. Nonexistence of a partial signing gives independent marked incidence columns and therefore Σ(2L−3h)≥0.

For a pure root y let F=N(y), independent since every spoke is bare. Its n−p users in C outside F have bare and marked hits b′ and h′ into F. The aggregate bare and marked hits S₀,M₀ count the R and h at positive anchors with the p counts at pure anchors added to S₀. Use δ = Σ(2−b′)₊ and τ = Σ(b′+h′−2)₊. Use cost columns of mass 2τ. Require S₀+δ≥2(n−p), τ≥M₀−δ and τ≥S₀+M₀−2(n−p). The [pure direction](../../../active_contacts/Coefficients.md) and [anchor bounds](../../../pure_neighbourhoods/AnchorDemand.md) used by System concern exactly these users and the full ambient neighbourhood. At d=10 through 13 the deficit caps are 51,37,25+[m>0],13 respectively. The stronger 25 at degree twelve applies only when all users are low. At most 17−d low anchors occur for d≥10. Thus at least (p+d−17)₊ anchors are mixed. The lower bounds on Σ over F of b−1 are 61,73,82,99+γ respectively with γ from (0,0,1,3,3) at (p−m)₊ in the last case.

## Local and simultaneous constraints

* At a positive middle use the [orientation loss](../../H37/Contact.md) of 4h−8 on A or 4h−10 elsewhere, capped by 3h+[h odd] for h≤10. Let a be the maximum of this loss and 2L. Against the [doubled floor](../../../integration/MiddleAudit.md) at each start in C count 2R(b−1)+h(w−1)−a per positive middle and 2p(d−1)−2τ per pure middle. This is the angle inequality. No marked-position reimbursement or bare-spoke collision credit enters.
* Separately use the [local bound](../../H37/Stars.md) at each positive start. With k=8 on A and zero elsewhere, bare middles in C supply at most 8R+6 min(m,R) and pure neighbours of degree d supply at most 2(d−1) each. Marked middles supply at most 17h+3 min(m,h−k) before deducting 2L closures, since lows have w≤18 and mixed highs have w≤21. A critical neighbour of degree q in Q has w≤26−q. The [unfiltered 8/9 seeds](../../../critical_transfer/round3/Cascade.md) have minimum sums of heavy and compulsory large counts four and one, respectively. This is checked on 393 and 6,198 seeds. Hence deduct four on A at h=8 and one at h=9, including the case of Q-degree eight at h=9. Require these upper bounds to meet the doubled contact floor by positive type.
* By diameter every user of a pure neighbourhood sees F. Order its p positive anchors, assigning each user missing every pure anchor to the last positive anchor seen. Class i is safe in the anchor's neighbourhood, and may include all the missed pure and later anchors alongside it. Thus at most P = Σ from i=1 to p of (13−d+i) users miss all pure anchors. This gives the users row and the additional restriction z+j≤P below.
* Use the [private restoration bounds](../../../inactive_recurrence/round5/High.md) and the [H38 strengthened conflict estimates](../../H38/spanning/README.md#a-stricter-conflict-count-at-eleven) at degrees eleven and twelve. Here z counts users with no bare contact, i,j count users whose unique bare contact is at a pure or positive anchor respectively, and k=(i−d+p)₊+(j−p)₊. All these users belong to C. The estimates require K₄-freeness, no safe fourteen, diameter two and these definitions, independent of n. Here z+i+j≤28+m−p. The total capacity for conflicts is B+Σ(L−R) over positive anchors. The capacity for conflicts between zeros and singles is B+(13−d)(M₀−z).
* At eleven use z≤8 tightened to five when p≤2 and seven when p=3, with z=0 for p=0. Put a=(i−2(d−p))₊+(j−2p)₊ and v=(z−3)₊. The latter conflict demand is at least kv+a(z−2v)₊. For the total add the zero conflicts, at least max(z(z−1)/2−⌊z²/3⌋,⌈z(z−4)/2⌉), and the triple-group bound a(k−a−1)₊. At twelve use z≤3, total demand at least (z+k)(z+k−1)/2 and zero-to-group demand at least zk. Keep the [three-zero rules](../../../inactive_recurrence/round5/README.md#the-three-zero-charge) and [threshold h+R≥k+z+1 on zeros](../../H37/Stars.md). A given positive vertex can occur as such a user at most |Y|−(b−R) times. All integer options are tested.

## Comparisons after a pure deletion

Delete y and F. Immediately the widths are

    W′ = W − 2 Σ_F w,
    V′ = V − 2 Σ_{F∩C}(b+h+R) − 2 Σ_{F∩Y} p.

These identities use the independence of F. If F meets A then the remaining inherited marked graph admits a good colouring. Otherwise one additional deletion of an active of Q-degree at least nine suffices. All its Q edges are still present so this costs at least eighteen units of each width.

Form the two triangle-free comparisons, each containing the surviving bare edges and one colour of marked edges. Each independent set is safe and could adjoin y, so its order is at most twelve. For either comparison of order N with l surviving vertices in C, apply the [terminal inequality](../../H36/README.md) bounding 1000 times the edge count plus β times the degree sum in C from below by tangent(N,l,β). The [computation](../../H36/Terminal.py) uses the imported T₁₁ and T₁₂ edge tables. It applies here at N=52 through 60, β=0,100,175,270. Summing both comparisons and doubling gives, for the actual number r of further deletions,

    1000 W′ + 2β V′ ≥ 4 tangent(66−d−r,28+m−p−r,β) + r(18000+36β).

Use r=0 when p>m. Otherwise take the smaller right side at r=0,1 and, for p>0, add the floor of the difference from the direct bound divided by p for each active anchor. If there is even one active anchor then r=0, so the total added is permitted. Sum over all pure roots at the actual widths and separately over each pure type at the stated upper caps. The same incidences are used in both sums.

## Integer verification

[Prices.json.gz](Prices.json.gz) stores one chain for each m in increasing order. Entries are (m,Wcap,Vcap,B,next,prices), with missing prices zero and array keys decoded as tuples. Numerical optimisation proposed the integers. Every check uses unbounded integer arithmetic. At scale S=10¹³ the verifier computes the least value q, capped above by zero, of

    λ·f + S f[B]

over incidence columns f. The price λ is nonpositive on lower bounds and unrestricted on equalities. The total column mass is at most 20,000, from 67 vertices, at most 435 edges, at most 39 private choices and at most 2·39·13² clipping units. Since Σ f[B] with actual multiplicities equals −2B₀, each host with right side r satisfies

    2S B₀ ≤ λ·r − 20000 q.

Maximise over the stated placements, divide by 2S and round down to obtain the next B. A negative result contradicts B₀≥0.

[Incidence.py](Incidence.py) checks endpoints and the angle kink on vertex columns, and endpoints on incidence columns. Interpolation preserves mass. [Scalar.py](Scalar.py) independently reconstructs the prices from the scalar degree formulas, reevaluating every intermediate link size, private count and comparison floor. Both give the same minima. [Verify.py](Verify.py) compares both evaluations, computes the right side twice, and checks [Bounds.csv](Bounds.csv) including the column counts, minima and adjusted numerators. No unresolved search or floating-point conclusion removes a bit.
