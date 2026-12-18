# Order 67 and the lower frontier

**Computer-assisted theorem.** Let G be a K₄-free simple graph on 67 vertices. If at most **29** vertices have bare degree at least six, then G has a safe set of size at least fourteen and a clique transversal of size at most 53. An edge is bare if it lies in no triangle. A safe set contains neither a triangle nor a bare edge. This uses the project's convention that the transversal meets maximal cliques of size at least two. See `exists_safe_iff_transversal_le` in [Order67Reduction.lean](Order67Reduction.lean).

| High count | Heavy population covered | Remaining | Evidence |
|---|---|---|---|
| ≤25 | All | None | [Earlier result](Order67G11TwentyFive.md) |
| 26 | All | None | New computer-assisted proof below |
| 27 | All | None | New computer-assisted proof below |
| 28 | All | None | Weighted deletion and conflict graph |
| 29 | All | None | Pure-root contacts, strict cuts and weighted deletion |

Consequently any order-67 counterexample has **H≥30**, with no restriction on the heavy population, width or independence number. Combined with the [separate upper checkpoint](order67_exclude44/Order67Finish44.md) at `38faf8bb406558073417f2babbd4dcb1223d0485`, the remaining interval is **30≤H≤43 in the branch where the marked graph admits no two-colouring without a monochromatic triangle**. The lower bound here covers both colouring branches.

## Status and reproduction

The proof combines the [earlier 25-high theorem](Order67G11TwentyFive.lean), the graph arguments below, published Ramsey bounds, two catalogues and exact arithmetic. The checker verifies 53 strict integer bounds across 1,538,691 columns, including an auxiliary debt bound. The comparison estimates use Theorem 2 and Tables 5 and 15 of [Goedgebeur and Radziszowski](https://doi.org/10.37236/2824). The two published counts supply catalogue completeness. The checks verify the representatives and derive the needed numerical bounds. See [the floor proof](order67_lower/Order67LowerFloors.md), [the order-39 argument](order67_lower/Order67LowerCatalogue.md) and [the overlap proof](order67_lower/Order67LowerOverlap.md).

The following commands work in the repository or the extracted replay package, using Python 3.10 or later and a C++17 compiler named g++ on Linux. Keep assertions enabled. The first command after changing directory checks the full new argument's arithmetic, including the catalogue overlaps, strict cuts, deletion table digests and all prices. The last command separately regenerates the original regional diagnostics. SciPy and NumPy are needed only to search for new prices with `--fit`.

```sh
cd order67_lower
python3 -B VerifyLowerFrontier.py
(cd diagnostics && python3 -B Order67G11ElevenSweep.py ../..)
```

The [combined log](order67_lower/verification/complete.log) reports the number of columns, uncorrected gap, rounding allowance and corrected upper bound for every price file. The two existing 25-high scripts also checked 312 noncolourable and 78 colourable cases. Regressions for the previous frontier, double, quad, quint, seven, ten and eleven families are in [verification](order67_lower/verification/).

### Lean scope

The intended endpoint names remain `safe_fourteen_of_at_most_twenty_nine_high` and `transversal_of_at_most_twenty_nine_high`. Their complete proofs have **not** been compiled in Lean. Connecting the graph reductions to the price systems and certifying the finite enumerations in the kernel remain work for formalisation. The fourteen new modules were checked with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. With those dependencies on LEAN_PATH, run `bash order67_lower/VerifyLowerLean.sh` at the repository root. The [axiom log](order67_lower/verification/LowerLean.log) includes source hashes. Only propext, Classical.choice and Quot.sound appear.

| Part | Lean checks |
|---|---|
| Links and safety | [Type classification](Order67G11LowerLinks.lean), [safe exchanges](Order67G11LowerExchange.lean), [optional live-donor bound](Order67G11LowerIncoming.lean) |
| Contact accounting | [Reversal](Order67G11LowerReverse.lean), [repairs](Order67G11LowerAllocation.lean), [marked subset bound](Order67G11LowerTail.lean), [cross contacts](Order67G11LowerCross.lean) |
| Live deletion | [Nine-link test](Order67G11LowerNine.lean), [strict-drop arithmetic](Order67G11LowerDrop.lean), [odd-link exclusion](Order67G11LowerOddLink.lean), [weighted terminal arithmetic](Order67G11LowerTerminal.lean) |
| Summation | [Pure-twelve alternatives](Order67G11LowerTwelve.lean), [pure-root sum](Order67G11LowerPure.lean), [dual summation rule](Order67G11LowerDual.lean) |

## Where the old prices failed

A high vertex has bare degree at least six. A heavy vertex has bare degree at least eleven. The older regional bounds controlled the number X of heavy vertices at H=26.

The [initial audit](order67_lower/diagnostics/Order67G11ElevenSweep.md) includes [each exact trial](order67_lower/diagnostics/elevenSweep.csv) and [all tied local profiles](order67_lower/diagnostics/elevenExtrema.csv). At twelve heavies the old region 20 changes from −500,057 to +34,952,144. The least positive failure is +988,964 in region 1. Eighteen of 38 offers fail. This is a failure of the old prices. The new argument covers every heavy count and does not need to preserve it in the completion. The old eleven-heavy Lean import chain is incomplete in this checkout. In particular Order67G11LampWidth imports the missing Order67G11Five module. Its region arithmetic was replayed directly. The new reduction does not use the eleven-heavy conclusion.

## From a counterexample to columns

Assume there is no safe fourteen-set. Each open neighbourhood is safe by K₄-freeness and the definition of a bare edge. Thus all degrees are at most 13. Use `preserve_spare` in Order67G11TwentyFiveAssembly. Add an edge between nonadjacent highs with no common neighbour while possible. It is bare, destroys no previous bare edge, creates no triangle and preserves the high set. Thus the safe-set cap persists. Take all labels and counts in the completed graph.

Write H for the number of highs and L for 67−H. Write d,b,h=d−b for degree, bare degree and marked degree. Write t for the number of high bare neighbours and s for the number of high marked neighbours. Each marked neighbour must have a mate in the marked link, so h is never one. For b≥11 the possibilities (d,b) are (11,11), (12,12), (13,13) and (13,11). In the last case there is exactly one triangle at the vertex. The full list at d+b≥22 also includes (12,10), (13,9) and (13,10), with no further possibilities.

At each y extend its marked link to a maximal triangle-free graph F on the same h vertices, with independence number k. This is the SharedRoot construction. Every vertex of F has degree at most k. The profile loop takes the lower bound δ on minimum degree and the edge lower bound m of Order67G11Verify.profiles, strengthened exactly as in Order67G11TwentyFiveVerify.local_maxima by `minLink_le` in Order67G11TwentyFourLink. The empty link has k=0. The bare neighbours together with a maximum independent set of F are independent in the original graph. The anchor bounds in Order67G11AnchorLimits and Order67G11AnchorTwelve give b−t≤6 when b+k≥11 and b−t≤5 when b+k≥12.

A good colouring assigns two colours to the marked edges with no monochromatic triangle. In the absence of such a colouring use a=1 on the union A of the active supports of **all** critical subgraphs of the marked graph, a=0 elsewhere. For the colourable bound simply set a=0 everywhere. Live vertices have at least eight internal marked neighbours, so b≤5. The critical independent-set estimate `unselected_ge_four_of_indep` gives h−k≥4, by restricting the chosen independent set to the witnessing core. When a=1 and b=5, h=8 and t≥3 by `live_eight_three` in Order67G11ActiveFourContacts.

Group vertices by p=(b,t,a,[b=d]). Keep individual vertex multiplicities for each d,b,t,k,a. Count every bare and every marked edge once as an unordered pair of groups, adding both orientations to the incidence equations, even on the diagonal. The bare incidences split into t high and b−t low endpoints. A pair requiring an absent bare incidence can be omitted. The marked incidences sum to h per vertex and those leaving A sum to at most h−8 per live vertex.

## Contact supply

For a marked incidence y→v put
`u(y,v) = h_y − 1 − deg_{F_y}(v)`.
Count these units by ordered group pair, recipient first. Their sum at y is at most h(h−1)−2m. In addition, for each i=1,…,11 the sum of u over high recipients is at most i times their number plus the sum of (u−i)₊ over all recipients. Each u lies between h−1−k and h−1−δ. The chord of the convex positive part on that interval, evaluated at the upper bound on the sum and rounded down, gives exactly `tail` in [Order67Lower.py](order67_lower/Order67Lower.py). For an endpoint or constant interval use the corresponding linear or zero bound.

At a root v let B(v,x) count bare edges from an outsider x into N(v), and U(v,x) count nonisolated vertices in the common neighbourhood. Sum λ(v,x)=min(4,2B+U) over outsiders. Every contribution y to U has v and x at distance two in the actual marked link at y. They remain nonadjacent in F_y. Consequently the incoming u units at v cover the whole U sum. Define

```
R = Σ_bare y 2(b_y−1) + Σ_marked y (2b_y+u(y,v))
C = 4(H−[v high]−t−s)
    + Σ_bare y 2(b_y−t_y−[v low]) + Σ_marked y (2(b_y−t_y)+u(y,v)).
```

Bare incidences from a neighbour y other than the return to v end outside the closed neighbourhood, since a bare edge lies in no triangle. Thus R upper bounds the raw sum of 2B+U. C replaces the bare contacts to high outsiders by four each, retaining all u units. In particular C covers the sum of λ plus the unused λ allowance at high outsiders. One marked neighbour has 2b_y+u≤22, since h_y≥2, the link has no isolates and d_y≤13. A low or high bare neighbour gives at most 8 or 24, respectively. This proves the raw feasibility filter in `domain`.

The simultaneous floors for R and C come from Order67G11TwentyFiveContact with the helper `floors`. Its use of H=25 is only via 25≤H for the ten-root clipped estimate. When b=d=10 and 19+t≤H, use `ten_clip_estimate` directly for C≥124. At d=13 and b≥9 use R≥192 from `Three.next_floor`. The two rows are summed separately for each group.

### Pure roots

For b=d≥11 let Z be the outsiders having zero bare contacts. The bounds on |Z| are 8,3,0 at b=11,12,13. Indeed Z has no bare edges to the independent set N(v). Any independent subset of Z can be adjoined safely, so at b=11 it contains no independent triple. If |Z|≥9 the K₄-free graph on Z must have an independent triple by R(3,4)=9. At b=12 all pairs must be adjacent and at b=13 even one is impossible.

Each anchor y in N(v) has at most 14−b private outsiders, those having y as their unique bare contact, by the private-group bound in Order67PrivateGroups. At most b_y−t_y of them are low. Put D₀=Σ_y(14−b−(b_y−t_y))₊. Counting low zero, private and other outsiders and giving every high outsider four yields
`C ≥ 4(66−b)−2b(14−b)+2D₀−4|Z|`.
For b=11 the lower bound is also at least 148 when |Z|≥6 and at least 150 when |Z|≥7 by `large_contact` and `eleven_seven`. For b=12 and |Z|=3, `twelve_three` gives total private deficit ≥6, hence λ sum ≥168. The function `private` takes minima over every possible integer |Z| and D₀ to obtain the indicated linear bounds.

For the additional anchor row let I be the b−t low anchors. At least 66−b−Σ_{y∈I}(b_y−1) outsiders avoid all bare contacts to I. Each high anchor can have at most 13−|I| bare neighbours among these outsiders. Such neighbours form an independent set which joins I safely. Count avoided outsiders twice, paying for at most |Z| zeros twice and at most t(14−b) private outsiders once. This gives the `anc` row, retaining the individual low degrees in `count_uncovered` of Order67G11AnchorLimits.

### Reversal and simultaneous repairs

At a low root v put σ(v)=Σ_{x high outsider}(4−2B(v,x))₊. In C every high outsider pays four **and** its U allowance is still present, so λ+σ is covered. Reverse exactly these charges to high x, obtaining τ(x) with the same total. Then

```
τ(x) ≥ 4(L−d_x+t_x+s_x) − 2 Σ_{y bare to x} (d_y−t_y).
```

Indeed y has at most d_y−t_y low ordinary neighbours. The code weakens d_y to 13 unless y is pure. See Order67G11LowerReverse. The nonnegative slack variables for the low and high groups are these totals. The `exchange` row permits the low total to dominate the high one.

When h≥5 let I(v)=Σ_{x low outsider}(2B(v,x)+U(v,x)−4)₊, otherwise put I(v)=0. A positive I requires b≤8 and the basic floors. Both R and C pay I in addition to their floors, retaining σ at low roots. This follows termwise from the clipping, or from `Repair.remaining`. Use I copies of the receive column at v. The sum equals the sum of `Triple.outgoing` over low roots by Order67G11TripleFlow.

Every low d=13 root requires one unit in its group. A receive column there already pays one. Otherwise take one of the following repairs.

* Give one extra unit in both R and C, beyond 186 and 186+σ.
* Give six extra units in R.
* Use six units of the outgoing total.

For the last alternative, if R=186 use `Repair.reverse_six`. If R≤191 and C=186+σ, apply `Repair.active_six` from Order67G11FuelSix. To see that its H=26 parameter may be replaced by the actual H, its only use is the transfer in Order67G11RepairRemaining. Direct counting gives
`R+σ=C+2Σ_{x high outsider}(B(v,x)−2)₊`.
The rest of the proof uses only R≤186+2 times the total bare excess and R≤191. Equivalently the marked debit in the original formula is 2(t_y+2[y high]) because a marked neighbour has b_y≤11. This proves all repair, receive and flow rows simultaneously. See the [allocation details](order67_lower/Order67G11LowerRepair.md).

## Comparisons and exact replay

In the good-colouring case take all bare edges and one colour in each comparison. Both graphs are triangle-free and every independent set is safe. For their degrees i,j at a vertex we have b≤i,j≤d and i+j=d+b. For the edge floors T₁₂ in [the arithmetic note](order67_lower/Order67LowerFloors.md) put
`f(i)=2(i²+T₁₂(66−i))−67i`.
For this colourable argument through 28, only the refinement at 56 is needed. The summed closed-neighbourhood inequality gives Σ f≤0 in each graph. The code takes the negative minimum of f(i)+f(j)−μ(d+b−i−j) over all pairs with i+j≤d+b and i+j>2b if h>0. In particular the total score is at least zero. At 26 the parameter μ is 53 and there are no required deletions.

At 27 use μ=41. Each h=2 vertex belongs to just one triangle. For each distinct triangle containing such a vertex choose a spoke at that vertex whose colour occurs twice in the triangle. Delete it from its comparison. No other triangle uses that spoke. Every triangle still has both colours, so the comparisons remain valid and every originally marked vertex still has at least one marked incidence between the comparisons. If there are l degree-two marked vertices, at least l/3 edges disappear, hence Σ(d+b−i−j)≥2l/3. Triple the negative minimum and subtract 82 per such vertex. The total is still nonnegative.

At 28 let N count marked edges which are never in the minority colour in a triangle, M count marked edges and T count triangles. Then N≥M−T. For each y the number of original triangles there is at most the number of edges in its completed link. Therefore 6N≥Σ h(4−h)+Σu. This is the tri row. Connect two never-minority edges when they share a triangle. This conflict graph is triangle-free. Three pairwise incident edges form either a triangle, which must have a minority, or a star, whose other endpoints would span a triangle giving a K₄. On at least j(j+1)/2 vertices a triangle-free graph has an independent j-set. Use a degree at least j, or delete a closed neighbourhood of size at most j and induct. Remove that independent family of edges from the comparisons. Both colours survive on each triangle, so the argument for the comparison degrees still works, with Σ(d+b−i−j) equal to twice the number removed. For deletion counts 0 through 7 take respective upper bounds on N of 0,2,5,9,14,20,27 and infinity. These are consecutive ranges starting at the triangular numbers. Use μ=53 and require at least 106 per deletion.

In the noncolourable case the excess check bounds Σ_A(h−8) strictly below 103. The internal excess e subtracts one per crossing marked edge, so it is even and lies between 8 and 102. The [live deletion proof](order67_lower/LiveDeletion.md) gives a loss row for the actual live size, internal excess and shortfall Σ_A(5−b). Match exactly one row via the four equalities. At H=26,27 and e≤28 use the weighted inequality of that note, otherwise the plain inequality. Both give a score at least 39·1336, including the row's contribution. The five slices 8–14, 16–22, 24–28, 30–48 and 50–102 cover every possible even e at H=26,27. At H=28 use the [weighted recursion](order67_lower/StrongerDeletion.md) and the [overlap bounds](order67_lower/Order67LowerOverlap.md). Here the target is 87·1336 in all four slices. The strengthened bounds use two House of Graphs catalogues with 2,657 and 6,592 isomorphism classes. Their completeness is an explicit published input.

### The 29-high split

In the colourable case the [thirteen prices](order67_lower/Order67Colour29.md) cover every number of never-minority edges. The extra split at zero, one and two guaranteed deletions uses the dichotomy for pure roots of degree twelve. The largest corrected numerator is −184,429,249 at one deletion in the short branch.

In the noncolourable case the full excess price bounds Σ_A(h−8) strictly below 103 with corrected numerator −531,624,661 relative to that target. The internal excess e is therefore even and belongs to [8,102]. For e≥32 use the [nine-link refinement](order67_lower/StrongerDeletion.md) of unweighted deletion, with target 39·1336. For e≤30 use [cross contacts and the pure-root sum](order67_lower/Order67Small29.md) with weighted target 87·1336. The [strict cut](order67_lower/Order67StrictCut.md) applies in case E, where the live size is at most 38. The following table gives the largest final upper numerator in each range, after rounding. For the first range the preparatory width and population bounds are proved before applying A through C.

| Internal e, even | Final certificates | Largest corrected numerator |
|---|---|---:|
| 8–14 | A, B, C | −8,402,518,560 |
| 16–22 | D, E | −52,199,526,593 |
| 24–30 | F | −2,974,522,624 |
| 32–38 | e32 | −429,957,814 |
| 40–46 | e40 | −36,574,683,713 |
| 48–102 | e48 | −55,288,528,632 |

### Integer verification

The checker writes inequalities as Ax≥b and equalities with unrestricted prices. The multiplicities x are nonnegative. For scale S=10⁸, score c and target K, if P is a price vector then

```
S(c·x−K) ≤ −SK − P·b + Σ_f limit(f) max(0, max_{j in f} (Sc_j+P·A_j)).
```

Equality prices can have either sign. All other prices must be nonnegative. Families have total mass bounded by 67 vertices, 435 edges of each kind, 67·13·12 ordered units, 8·67² reserve units across both sides, 67 repairs, 39·67² incoming payments and one deletion row. Each contact costs at most 39 before clipping. Thus the entire rounding allowance is charged, even on zero-multiplicity columns. [The replay log](order67_lower/verification/complete.log) records strictly negative integers after this allowance. Neither a solver nor a convex hull is trusted for the exclusion. Replay checks every column, including all applicable rows of the 194,348-row table.


Each hypothetical graph therefore gives a score at least its target in one of the checked cases. The strict upper bounds contradict that score. Together with the established result through 25 highs this proves the claimed safe-set bound. In a K₄-free graph the maximal cliques of size at least two are exactly the triangles and the bare edges. The complement of the safe set meets them all and has size at most 67−14=53.
