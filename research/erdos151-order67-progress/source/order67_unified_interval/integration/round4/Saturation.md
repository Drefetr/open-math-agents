# Audit of the reduction to the saturated 111-edge case

Paths start at `order67_unified_interval/`. The audit uses the files at `124095dc99a4bf61074b1d602e31d0ffe993d799`. Run both checks with Python 3.11+, GNU C++17 and assertions enabled.

```sh
bash hall/edge111/Saturation/Replay.sh .
python3 -B integration/round4/Saturation.py
```

The first command includes the full order-eight search, the published incidence prices and the weighted recursion. The second independently checks the prices with integer arithmetic and a weaker private-group input. It also takes the zero-bare base profiles from the original generator and resolves every residual profile without branching. It does not repeat the one-bare search. The graph reasoning and finite checks have no Lean formalisation here.

## Scope and inputs

Work on the reduced noncolourable branch with 25 active lows A, 42 exterior positions Y, internal marked minimum degree eight, ambient maximum degree thirteen, K₄-freeness and no safe fourteen. Use ambient bare labels. Write d for full degree inside A, b for a vertex's internal bare degree, B for the number of bare edges inside A, u for the total ambient degree shortfall there and e for **induced marked** excess. Thus the full internal excess is e+2B. Import e ≤ 22 from `critical_transfer/round3/README.md` with its historical dependencies. No equality with either critical excess is used.

We use the exterior comparison from `active_contacts/round3/Weighted.md`. Take all bare edges and one colour from a good red/blue colouring of inherited marked edges on Y. A triangle in this graph would be monochromatic. An independent set is safe since any ambient triangle on it would have to use the other colour throughout. For the local exchanges the same comparison exists on Y with up to two vertices of A adjoined, by the small number of lows and the historical obstruction bound in `critical_transfer/RoundTwo.md`. The comparison can change between exchanges. It must remain fixed within each private-group test.

The local neighbour bound from `critical_transfer/round3/Local.md` uses the **full** internal degrees. At d from eight to twelve the sum of neighbours' excesses over eight is at most 14, 13, 12, 10, 4 respectively. These follow by subtracting the required exterior contacts 26, 32, 38, 45, 56 from 5d. Degree thirteen would need 71 > 65. The coverage inputs are imported from `inactive_recurrence/Coverage.md` and `integration/round3/Private.md`.

## Restoration at B = 2

By `inactive_recurrence/round3/RestoreExtra.md`, a safe eight in Y of cost below 18 must hit exactly seventeen distinct positions of A, once each by bare edges. The eight missed vertices form a base F with at most one internal bare edge, say b₀ in total, and no safe six. Group the other vertices by their unique label in the safe eight. Group members with the same label are independent because their spokes are bare. To cover each of the 2−b₀ remaining bare edges delete at most one private endpoint, leaving at least 15+b₀ private vertices. Only F can still contain bare edges among the retained vertices.

The following details justify the pruning in `hall/edge111/Saturation/Profiles.cpp`.

* Delete a maximum-degree vertex among the non-prescribed vertices at each step. Reversing this order satisfies the degree condition in the generator. The new neighbourhood must be safe. A previously safe set extends exactly when it meets that neighbourhood independently. Duplicate removal checks an actual isomorphism fixing the possible bare pair setwise. The resulting 75 and 1,348 base classes also agree with `inactive_recurrence/closure43/RestoreOne.md`.
* Each member has a safe mask of neighbours in F. Any t ≥ 2 members of one group cannot all meet a safe (7−t)-set independently, since dropping just their label would yield fourteen. No group of four survives. Each nonempty group then contributes at most two members beyond its first. At least 7+b₀ such units are present. Delete members until exactly that many units remain, ignoring singletons. The search tries every decomposition into pairs and triples fitting eight labels.
* For t ≥ 4 members from two groups, drop their two labels. In a safe (8−t)-set meeting all masks independently, the only possible triangle in the combined fourteen uses a cross edge and a shared base neighbour. An eligible cross edge requires an independent mask intersection by K₄-freeness. Testing whether the union of these intersections hits each such set is necessary.
* At a base vertex the degree in F plus the mask occurrences is at most twelve. Counting each group's occurrences h as (h−1)₊ instead gives at most five. Indeed the retained neighbours are safe and can be joined to the eight labels except those supplying a neighbour. Partial internal degrees give lower bounds on neighbour excess and upper bounds on the allowed sum because the local caps decrease.
* For a proposed set X of degree-twelve base vertices start with total degree bound 11|F|+|X|. At x in X the number a of base neighbours in X is at most one. The proposed neighbour allowances exceed eight by 3 deg_F(x)+a in total, but only four units are possible. Deduct the largest positive saving over x, maximise over X, then subtract the base degrees for the mask budget. This avoids charging the same neighbour twice.
* Nondecreasing cost order within each group size permits repeats. All remaining costs are bounded below by the current cost in that size or the cheapest eligible pair cost. When a pair cannot repeat, the following index lower bounds every later pair. This justifies the early exits even if the following index itself is unavailable. The memoised pair filter uses the same shared intersections. At degree eleven a double hit is impossible, at twelve any hit is impossible, and a saturated five-unit bound forbids any double hit.

The one-bare search reaches no residual profile. All 3,090 zero-bare leaves have seven pairs. In `Cross.py`, each uncovered safe extension gives a disjunction. Branching on one edge of it retains every true completion in at least one branch. A forced private K₄, or a private triangle with a common base neighbour, persists under extension. The partial positive excess sum is at most 22+2b₀ because only the bare edges inside F still contribute bare incidences to partial degrees. Base neighbour bounds remain necessary as private degrees increase.

### Short independent check of the leaves

`Saturation.py` removes 749 leaves by the base neighbour bound alone. For each remaining pair of groups it enumerates safe fours, extracts all disjunctions and keeps every forced edge from a one-edge disjunction. Those edges alone imply K₄ on 2,340 more leaves. The last leaf has base adjacency masks

    56 216 224 163 67 141 150 110

and private masks in group order

    (27,52) (27,69) (14,117) (14,241) (38,217) (76,179) (106,149).

Number positions from zero within each list. Base vertex 1 has partial degree eleven and its base neighbours already consume nine of its ten allowed excess units. The safe four of mask 54 with groups 3 and 6 forces private edge (6,13) or (7,12). Private vertices 6 and 12 both see base vertex 1. They already have partial degrees eight and nine from their masks and the forced edges. Either alternative brings their combined excess to at least two. Thus even the last profile fails.

The safe eight floor is consequently 18 for B = 2 and e ≤ 22. Use the safe five, six and seven floors 6, 11 and 14 from `active_contacts/round3/Weighted.md` and the sources identified in [Recursion110.md](Recursion110.md). In `Weights.cpp` the recursion is confined to actual costs zero through three. It tests independent prefixes, nonneighbours, reciprocal support, Mantel and the two sides of each cut as justified in that note. Four is charged only to the omitted high-cost class. The three profiles through clipped cost 100 are (0,0,26,16,0), (0,1,24,17,0), (0,2,22,18,0), all at 100, also checked by the independent recursion. Hence K = 125−e−2B−u ≥ 100, excluding e = 22 at B = 2.

## Charging the incidences

Use the score 30(w₂+q₀)−12ℓ of `critical_transfer/round3/README.md`, where w₂ clips exterior hits at two, q₀ counts reached positions and ℓ counts marked singles. Each anchor has at most five singles. Its marked singles induce a triangle-free graph bipartite after at most one deletion (only a five-cycle needs one). Put the larger independent side with the unreached positions, the smaller with the bare singles of this anchor. If j and h are the respective numbers placed, 5j ≥ 2ℓ and 2j+h−ℓ ≥ 1 for each nonempty marked group using its own ℓ. Bare singles miss every other single at that anchor. An independent selection in the comparison from the first set and i private groups can still take all but those i anchors. This gives the private caps of `integration/round3/Private.md`. With q equal to q₀ minus the total j, the score is at least 30 times

    q + max(q, 2q−cap) + [ℓ>0].

The minimum ignoring the final unit gives f(d) = 52, 63, 75, 84, 96, 113. Our check uses cap 40 at d = 8 and comparison order 16, where the original saturation code uses 27. With two unhit additions this weakens the degree-eight floor from 57 to 56. The required inequalities still hold.

At an exterior vertex y with two or three contacts and at most one marked contact the contacts are mutually nonadjacent. Use the payments of `critical_transfer/round3/Bare.md` at each root v. A partner with no common neighbour enters the unhit comparison. All such partners here may enter together. A partner with at most one common neighbour and no bare edge to it can instead enlarge the anchor set. Multiple such additions are safe and cost at most 60 per exterior incidence. For d = 9,10 a blocked unit intersection, or a double intersection at a partner with b ≤ 1, earns the private credit. If ℓ is positive its extra unit already suffices. Otherwise place the partner in the group of a common anchor, choosing the bare edge if any. It misses existing members by bareness. Dropping that anchor leaves at most one contact, marked, with retained anchors. All old selected positions miss the retained anchors. The enlarged group has size at most 14−d ≤ 5. These are alternatives at one incidence. Dividing the maximum gain by 13−d makes all payments at v affordable even if the maximizing exchanges differ.

For each y let k and j count all and marked contacts, D′ and L the corresponding internal degree sums, η the number of repeated hits beyond the first, T the number beyond the second and M the number of marked singleton hits. The loss relative to 60D′ is exactly 30(η+T)+12M. Put p = (30,60,60,45,−200) at d = 8,…,12 less 51b/(13−d). Define surplus as loss plus payments plus 60 less summed p. The independent checker uses units of 1/120. It verifies

    (13−d−σ)(60d−p) + 660(d−8) − 51b + 450σ ≤ 690 + 30f(d)

for every ambient shortfall σ. At y the b sum is at most B because a bare edge has no common neighbour. For k = 2,3 with j ≤ 1 the checker indexes by pair codegrees. Their sum equals η+T. For three contacts the triple intersection t is bounded below at each contact by its incident codegree sum minus its degree. It is bounded above by every pair codegree and by 22−D′ plus the codegree sum. This enumerates all shared intersections of loss below nine units of 30. At or above nine the intercept and price bounds alone suffice. A directed blockage of a unit intersection uses one bare edge at the partner. With t = 0 these are distinct there, and with t positive the checker permits all subsets at positive b.

For j ≥ 2 use η ≥ max(0,D′−25+k−j) and M ≥ max(0,L−2η). The combined lower bound is nondecreasing in η. The resulting surplus floors at k = 0,1,2,3 are 60,0,0,78. At k ≥ 4 the union estimate gives 210k−690. Also at every k,

    surplus ≥ 6(D′−25+k−j) + 12L + 60 − Σp ≥ 102j−90,

since 18d−p ≥ 102 and 6d−p ≥ −6. Reserve 78 for each k ≥ 3 and at least (102j−168)₊ in addition. The incidence sums cancel against the score, giving for B ≤ 3

    660(e+2B) + 450u + 78N + max(0,102c−168n) ≤ 19770 + 102B.

Here N counts k ≥ 3, c counts marked cut edges and n upper bounds the number of positions carrying them. Use N ≥ 15 from `inactive_recurrence/closure43/EightThree.md` and the exterior comparison. For an exterior with r inactive lows and m mixed highs one may take n = r+m. This and the B = 2 restoration bound transfer at reduced active order 25. Do not use the all-high peeling step below on arbitrary inactive lows.

## Endpoint at H = 42

At e = 22 the v3 masks restrict B to two or three, so only three remains. Reserving 78·15 leaves 426, less than 450, forcing u = 0. Use `inactive_recurrence/closure43/Peeling.md` and `Tight.md` on the mixed highs. If m > 0, then c ≥ 3m+2. Thus 138m+204 ≤ 426 and only m = 1, c = 5 fits. One detail needed here is that **five marked contacts alone do not determine k**. The sole mixed high y has surplus at most 78+426 = 504. At k ≥ 6 the union estimate gives at least 570, so in fact k = 5.

The marked price at y consumes 342 additional units. With 84 left, charge the fee (0,27/2,60,90) indexed by b, divided by 13−d, at each incidence. At y the marked price covers this fee with more than three units to spare at every type except (9,0). Distinguish its contacts of type (9,0). They have only three other incidences, so use divisor three there for the two- and three-contact payments. Ask for a further 5/2 per distinguished incidence at pure k ≥ 2. At k = 1 the fee follows from p+fee ≤ 60. At pure k ≥ 4 use 30d−p ≥ 210+fee−11b/2. The spare after 78, the fees and bonuses is greater than three.

The pair and triple checks give 996 and 35,636 cases with zero and two fee exceptions. Both exceptions have types (9,0),(9,1),(9,1), codegrees 2,2,1 and zero triple overlap. Both directions on the last pair are blocked. The bonus still holds and the only lost fees are on leaves sharing a bare centre. Since u = 0 all 13−d incidences are present. Enumerating three edges on up to six vertices, excluding bare triangles and waiving all possible such leaf fees, gives totals 81 for a matching, 87 for a two-edge path plus a disjoint edge, 90 for a star and 147 for a three-edge path. Only the matching fits.

The remaining three units require all five contacts at y to be distinguished. There are no zero-contact positions, no other k ≥ 4 and exactly fifteen k ≥ 3. Since K = 97, the singleton count is 5+14·3+27·2−97 = 4. Of the fifteen further incidences at least eleven then earn the 5/2 bonus. This contradicts the budget. Therefore m = c = 0, all exterior edges and spokes are bare, all active vertices have ambient degree thirteen and D = e = 22. This proves the hypotheses for the subsequent saturated Hall exclusion. No realisability inference or separate cut on E or X is used.
