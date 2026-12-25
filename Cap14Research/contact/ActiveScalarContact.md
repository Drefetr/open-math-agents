# An active bare-incidence bound at cap 14

This is an earlier two-cut argument with an exact integer replay. It uses no transfer assignment, supply budget, comparison table or proposed witness floor. The [direct Lean proof](../README.md) removes completion and the signing condition. The later [scalar theorem](../../GeneralCap14SmallScalar.lean) also handles every small nonempty support.

## Results and hypotheses

Assume `85 <= n <= 97`, `G` is K4-free, `graphCap G 14` and `Complete G`. Here completion means diameter at most two. Let `A` be the actual union of supports of all minimal noncolourable witnesses, `s=|A|`, `I=n-s`. Let `B` be the sum of *ambient bare degrees* on A, `D=6s-B` and `X` the sum of `max(0,d-10)` off A. Write `u=n-85`. In every formula below, edge classifications are ambient.

* The all-active case is impossible. In fact `I <= 35` is impossible. The scalar bound `18D+28X <= (n+1)(n-27)` holds through `I=50` without NoSigning. Through `I=48` one can use the old per-root allowance.
* Under `NoSigning G` the following stronger ranges hold. The scalar rows give the claimed inequality for every I up to the indicated limit. The impossible rows exclude every such I. The reserve is in the units of the displayed integer certificate at the last count.

| n | Through I | Conclusion | Reserve |
|---:|---:|:---|---:|
| 85 | 52 | scalar | 38 |
| 86 | 54 | scalar | 92 |
| 87 | 56 | scalar | 102 |
| 88 | 58 | scalar | 68 |
| 89 | 60 | scalar | 40 |
| 90 | 62 | scalar | 69 |
| 91 | 70 | impossible | 56 |
| 92 | 75 | impossible | 13 |
| 93 | 79 | impossible | 15 |
| 94 | 93 | impossible | 4 |
| 95 | 94 | impossible | 8 |
| 96 | 95 | impossible | 12 |
| 97 | 96 | impossible | 16 |

There is also an explicit general lower bound on B. Let `E=exc(J G)`, the excess of the *ambient* marked graph induced on A. Take `beta=0`, or take any lower bound on the excess of one actual witness. Under NoSigning,

    29 B >= (132+12u)s - 9 I + 10 E + 9 beta.

Equivalently `29D+10E+9 beta <= (42-12u)s+9I`. Since `D>=E`, this implies `9D+4E+3 beta <= (14-4u)s+3I`. In particular if a witness exists with order at least 21 and excess at least 8, there is no such reduced host for `n>=90`. Indeed `16 beta <= 3n+(11-4u)s` fails already at `n=90,s=21,beta=8`. The pair 27 and 16 similarly excludes `n>=88`. Neither pair is asserted as a graph theorem here.

`GeneralNoObstruction.lean`, `reduction_exists`, supplies Complete and NoSigning on a reduced host. The deductions apply to that host. There is no monotone transfer of the scalar count to a pre-completion graph. The hypothesis `safeSetCap n=14` is needed to identify this regime and deduce noncolourability by `GeneralColourability.lean`, `not_colourable_of_cap`. The contact cuts themselves work with the literal safe-set cap 14. If a witness exists, A is nonempty. No claim about the empty active set is needed.

## Degrees and two sets of marks

For each vertex v use the following statistics, also used in `ProbeActiveScalar.py`.

| Symbol | Meaning |
|:---|:---|
| `alpha` | Indicator of v in A |
| `d,b,m` | Ordinary, bare and marked degrees, `d=b+m` |
| `a,h` | Bare neighbours in A and its complement, `a+h=b` |
| `q,r` | Marked neighbours in A and its complement, `q+r=m` |
| `C` | Number of marked edges crossing the cut, `sum_A r=sum_off_A q` |

`GeneralContactEstimates.lean`, `graphSafe_neighbourhood`, `graphDegree_le_of_cap` and `graphDegree_split`, give `d<=14`. Completion gives `n-1 <= sum_{y~v} d(y) <= 14d(v)`. A nonzero m is at least two since each marked spoke is in a triangle. With NoSigning it is at least five. Indeed the link on the marked neighbours is triangle-free, and a bipartition would sign all spokes, with both signs present on a triangle. See `GeneralLower.lean`, `PaidDeletion.sign_link`. A triangle-free graph on at most four vertices is bipartite.

Let H be the edge union of all witnesses. Its vertex support is A. At each active v at least eight incident edges lie in H by `GeneralLower.lean`, `witnessDegree`. Thus `q>=8` and `D>=E=sum_A(q-8)`. Every edge of H is in at least two triangles of H by `GeneralLocal.lean`, `minimal_two_triangles`. H may omit edges of J. The distinction matters for the rank argument.

## Per-root repair estimate

For root v write `S=N(v)` and `O=V \ (S union {v})`. For `x in O` let `c(v,x)` be twice the number of bare neighbours of x in S, plus the number of nonisolated vertices in the graph on `S intersect N(x)`. Write `L(v,x)=min(4,c(v,x))`. For other x both costs are zero. The first term in c is directional.

Set `p(0)=0`. At j positive put `t=p(j-1)+j+1`, `p(j)=t-(tj mod 2)`. Any triangle-free graph with independence number at most j has at most p(j) vertices. Every neighbourhood has size at most j, and deletion of the closed neighbourhood leaves independence at most j-1. Equality at the preliminary bound t would force degree j at every vertex, whence the parity correction. This is the existing `privateCap` in `Order67Generalisation12CompactCheck.lean`.

Use the old marked-column limit `R(j)=p(j)` or the strengthened one

    R(j) = max_{0<=z<=j} min(12+z, 2z+p(j-z)).

For `j=1..9` the strengthened values are `2,5,8,12,13,14,16,17,19`. Define

    delta(d,b) = max_{0<=t<=14-d, j=15-d-t}
                   [2(16+[j!=1])t + 2bj + m R(j)],
    F(v) = 4(n-1-d) - delta(d,b).

Here and below square brackets denote an indicator. Both versions satisfy

    sum_x L(v,x) >= F(v).

There is a useful directional refinement. Let Y be any target set, and let w be the number of bare neighbours y of v with *no* bare neighbour in Y. Then

    sum_{x in Y} L(v,x) >= 4 |O intersect Y| - delta(d,b) + 2w.      (1)

The old whole-root estimate is `Order67G11CoreCharge.lean`, `strong_contact_of_dominating`. The theorem itself is parametric in the cap. The insertion wrapper for nondominating neighbourhoods has an extra cap restriction and is not used.

Here are the proof details for the two changes. An outsider is addable if it extends S safely. Choose a maximum independent set T of addable outsiders, `t=|T|<=14-d`. Let R0 be the full addable pool and M0 the nonaddable outsiders adjacent to T. The proof of `strong_meeting_bound` in the same file gives `2|R0|+|M0| <= (16+[j!=1])t`. Briefly, each member of `R0 \ T` has at least one T neighbour. Count it twice, with one extra charge if it has a unique T neighbour. At each anchor in T the private neighbours form a clique by maximality and there are at most two by K4-freeness. Completion gives at least one contact in S for the anchor. At saturation, two private neighbours must share distinct contacts in S with the anchor. Each is joined to the anchor by a marked edge, so otherwise it could be inserted into the saturated safe union, or the two neighbours and the anchor would form a K4 with the same contact. Thus the private charge is at most the number of contacts in S plus `[j!=1]`. Summing and using degree at most 14 proves the meeting bound.

For the remaining outsiders, a repair at y in S means that removing y allows their safe insertion. Pay 2 for a bare repair and 1 for a marked repair. These charges cover the shortfall from 4. Cost 2 arises from a single bare conflict or a single common-link edge. Cost 3 arises from a two-edge path in the common link. Larger costs have no shortfall. This is `pointwise_charge_bound` in `Order67Generalisation12ChargeGeneral.lean`.

The repair group at y consists of the nonaddable repairs missing T. All are adjacent to y, and the group has independence at most j since any independent subset could be inserted together with T into `S \ {y}`. For `vy` bare, every repair in the group is bare. Therefore the charge is at most `2j`. When counting only targets in Y, a bare anchor with no bare neighbour in Y has zero charge, freeing `2j>=2`. This proves the extra term in (1) since all other nonnegative charges may still be paid in full.

For `vy` marked let z be the number of bare repairs in the group. These are isolated in the group, so `z<=j` and the remaining triangle-free graph has independence at most j-z. Thus the charge is bounded by `2z+p(j-z)`. In addition, at least v and one common neighbour of v and y lie in `N(y)` outside the group. Its size is at most 12, and the charge is at most `12+z`. This proves the strengthened R(j). The relevant existing results are `meets_of_mem_repairGroup`, `bare_of_mem_repairGroup_of_bare_root`, `indep_card_le_j`, `group_charge_bare_le`, `group_charge_marked_le` and `sum_charge2_missA_eq_sum_groupCharge` in `Order67Generalisation12ChargeGeneral.lean`.

## Two directional cuts

Write `T_j` for the number of ambient triangles containing exactly j inactive vertices. The raw contact from active sources to all destinations satisfies

    raw(A,V) <= sum_v (2[b(a+q)-a] + q(m-1)) - 6 T_0 - 4 T_1 - 2 T_2.

The raw contact from inactive sources to active destinations satisfies

    raw(V\A,A) <= sum_v (2a(h+r) + qr) - 2 T_1 - 2 T_2.

Count ordered paths at their middle vertex v. A bare last edge rules out adjacent endpoints. In the first sum subtract a to exclude equal endpoints, and in the second sum the endpoint sets are disjoint. A nonisolated common-link contribution uses two marked spokes with distinct nonadjacent endpoints. Count all such ordered pairs, then remove adjacent pairs via triangles. The subtractions count precisely the inadmissible adjacent pairs, with the displayed orientation factors. Each possible nonisolated vertex is counted at most once per ordered pair.

Always `6T_0>=16s` by the two triangles through each oriented H incidence, and `2(T_1+T_2)>=C` because every crossing marked edge is in a triangle and each crossing triangle contains two crossing edges.

For the stronger version use two separate facts.

* `6T_0>=24s+3 beta`. The linear map from rational weights on the edges of H to the sum on each triangle of H is injective. Otherwise choose a nonzero edge coordinate and a minimal witness containing it. Every triangle of that witness touching a nonzero coordinate has both positive and negative coordinates. Delete the nonzero edges from this witness, colour the remaining proper subgraph by minimality, then restore the deleted edges by the signs. This contradicts noncolourability. Thus H has at least as many triangles as edges. Its degree sum is at least `8s+beta` by taking one witness of excess at least beta and using degree at least eight elsewhere. This is the argument of `order67_lean/exterior41/Rank.lean`, `triangle_rank`, applied by restriction to a witness. It does not require NoSigning.
* `T_1+T_2>=C` under NoSigning. Form the graph whose vertices are crossing marked edges, joining two when they form the crossing pair of a triangle. Any bipartite component permits signing just its vertices by the two colours. Every touched triangle has both its crossing edges in that component, hence both signs. Every vertex of this auxiliary graph has positive degree, so a false-signed edge on a triangle exists as required by the general predicate. Each component therefore contains a cycle and has at least as many edges as vertices.

There is one more loss when replacing raw by clipped contact. For a pure vertex p, meaning `m_p=0`, every path through a neighbour of p to a vertex of A has nonadjacent endpoints. The nonisolated common-link terms vanish. Hence

    raw(A,p)-raw(p,A) = 2 sum_{y in N(p)} q_y >= 16 a_p.

Meanwhile `clipped(A,p)<=4(s-a_p)`, and (1) implies `clipped(p,A)>=4(s-a_p)-delta_p`. Consequently the loss in `raw(A,p)` from clipping is at least `max(0,16a_p-delta_p)`. These are distinct destination columns and their losses add.

## Row inequalities and finite certificate

Take `(g,c)=(16,1)` in the basic case or `(24,2)` in the stronger case. For each row set

    KA = 2[b(a+q)-a] + q(m-1) - alpha(F+g+cr)
         - [m=0] max(0,16a-delta),

    KI = 2a(h+r) + qr - alpha cr - 2h[a=0]
         - (1-alpha) max(4(s-a-q)-delta,-2b).

Summing the active cut gives `sum KA>=0`, improved to `sum KA>=3 beta` in the stronger case. For the inactive cut apply (1) to target A. Since `w<=b` and clipped contact is nonnegative, one may replace the part `4(s-a-q)-delta` by its maximum with `-2b` while retaining `+2w`. Exchange the order of summation to get `sum_{v off A} w_v=sum_y h_y[a_y=0]`. The second raw bound now gives `sum KI>=0`. In particular the term `-2h[a=0]` applies on both vertex classes.

Two balance sums vanish identically. Write `L_b=h` and `L_m=r` on A, and `L_b=-a` and `L_m=-q` off A. Finally let `P=18 alpha(6-b)+28(1-alpha)max(0,d-10)` denote vertex demand. For coefficients `(k,x,y,l,w)` below maximize

    k P + x KA + y KI + l L_b + w L_m

separately on active and inactive rows, with maxima M1 and M0. The domains are `ceil((n-1)/14)<=d<=14`, `0<=b<=d`, `0<=a<=b`, `0<=q<=m=d-b`, `q>=8` on A, and m zero or at least two (five in the stronger case). No graph realization of a maximizing row is presumed. Then `k(18D+28X)<=s M1 + I M0`. A strictly negative upper bound with k zero excludes the range.

| Inactive count | Version | Marked limit | `(k,x,y,l,w)` |
|:---|:---|:---|:---|
| 0 to 35 | basic | old | `(0,5,2,96,96)` |
| 36 to 39 | basic | old | `(2,7,3,173,149)` |
| 40 to 46 | basic | old | `(4,5,4,176,109)` |
| 47 to 48 | basic | old | `(8,14,11,432,288)` |
| 49 to 50 | basic | strengthened | `(23,27,30,959,518)` |
| 51 to 58 within the stated scalar range | stronger | strengthened | `(2,2,2,69,36)` |
| 59 to 62 within the stated scalar range | stronger | strengthened | `(1,1,1,42,24)` |
| n=91, I up to 70 | stronger | strengthened | `(0,21,1,519,451)` |
| n=92 or 93, I up to 75 or 79 respectively | stronger | strengthened | `(0,1,0,23,22)` |
| n at least 94, nonempty A | stronger | strengthened | `(0,1,0,26,22)` |

For example, at n=85 and I=52 the maxima are 142 and 101. Their sum with multiplicities is 9938, below twice 4988. The same finite rows also give

    3(KA+23 L_b+22 L_m)+29 alpha(6-b)+10 alpha(q-8)
      <= 3(14-4u) on A, and <= 9 off A.

Summing gives the claimed lower bound on B.

The case `I=0` has a separate short proof. With the unmodified floor and all vertices active, `a=b,q=m`. The maximum of `2b(d-1)+m(m-1)-16-F` for `8<=m<=d<=14` is `-8-4u`. Summing contradicts `sum KA>=0` without any of the directional refinements.

## Scope and replay

From this directory run `python -B ProbeActiveScalar.py` and `python -B ProbeActiveScalarExamples.py`. The former uses only exact integers, including 3,458,740 evaluations in the two-cut replay. The latter checks 224 target sets on eight constructed K4-free complete graphs with exact safe-set cap at most 14. These include triangle-free circulants and complete tripartite graphs augmented with pure vertices. It checks the directional repair bound, raw triangle subtractions, and pure asymmetry for arbitrary targets. These small graphs do not furnish noncolourable witness examples.

The two cuts do leave a genuine arithmetic obstruction. `first_uncovered_profile` lists an integral histogram at `n=85,I=53` satisfying both balances and `sum KA=sum KI=0` with `D=21,E=0,X=165` and price 4998. It cannot describe a reduced host. There is only one nonpure inactive vertex, so `T_2=0`, and `C=14` forces `T_1>=14`. In the active cut the subtraction `4T_1+2T_2` then exceeds the used `2C` by at least 28, contradicting `sum KA=0`. This illustrates a specific loss of information in the relaxation.

The scalar proof by itself leaves possible active sizes up to 32, 31, 30, 29, 28, 27 at orders 85 through 90, then up to 20, 16, 13 at orders 91 through 93. These gaps motivated the width argument in the direct proof. This earlier graph proof and its numerical replay are independent of that argument.
