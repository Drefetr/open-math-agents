# Independent exterior recursion at induced e = 20

The test is conditional on the reduced, noncolourable H = 42 branch, with 25 active lows A, minimum internal marked degree eight, K₄-free ambient graph, maximum degree 13 and no safe fourteen. Let B count internal bare edges and u the total ambient degree shortfall in A. The calculation below concerns B = 2,3. It uses inherited labels throughout. No individual witness or critical-union edge count enters the test. All repository references below start at `order67_unified_interval/`.

## Transfer to a triangle-free graph

The marked graph on the exterior Y admits a good red/blue colouring. Otherwise it contains a minimal obstruction disjoint from the critical union, contradicting the definition of its support A. See `critical_transfer/RoundTwo.md` for the imported support result and `active_contacts/round3/Weighted.md` for the comparison. Keep the red edges and all inherited bare edges on Y to obtain F. A triangle of F would have three marked edges, all red. An independent set in F has no bare edge and any ambient triangle inside it would be all blue. Thus F is triangle-free, and every independent set in F is safe. For y in Y write k for its number of contacts with A, including both labels. Its degree in F is at most 13−k. These conclusions also hold when Y has mixed highs.

For an independent t-set, the missed positions in A have safe cap 13−t, since any safe subset of them can be adjoined. Each reached position costs at least one contact. The following are imported lower bounds on the sum of k, with their uses checked here.

| t | B = 2 | B = 3 | Justification |
|---|---:|---:|---|
| 5 | 6 | 4 | At cap eight, with at most two bare edges an order-20 set would contain 18 bare-free positions and two further vertices, excluded by `pure_neighbourhoods/five/Caps.md`. For three bare edges remove up to three endpoints and use the order-18 bound in `pure_neighbourhoods/five/Nineteen.md`. |
| 6 | 11 | 10 | At cap seven and at most two bare edges use order ≤ 14 from `active_contacts/round3/TwoBare.md`. For three, remove one endpoint first. |
| 7 | 14 | 11 | Use the two-bare part of `critical_transfer/round3/TwoBare.md` at e+2B = 24 ≤ 30. For three, remove at most two endpoints and use order ≤ 12 at cap six with at most one bare edge from Caps. |
| 8 | 18 | 17 | Use `inactive_recurrence/round3/RestoreExtra.md`. At B = 2 use also `hall/edge111/Saturation/README.md`. The search there uses an upper bound of 22 on induced marked excess, so its partial excess bound 22+2b still applies at e = 20, with b the bare count in the missed base. |

The eight-set costs rely on these restoration results. There is no assumption of saturation of A, purity of Y or equality at excess 22. The imported Ramsey upper bounds for R(3,t), in order for t = 1,…,8, are 1,3,6,9,14,18,23,28 as used in Weighted. In particular the numbers of vertices of weight at most 0,1,2 are at most 13,17,27 respectively, since otherwise an independent five, six or eight violates its floor.

## Computation and induction

`Recursion110.cpp` checks all 163,185 weak compositions of 42 into five classes. The fifth class consists of vertices with k ≥ 4, charged four in the clipped total H′. Only the other four classes enter the recursion, with deficits d = 3−k. For a safe set of size t ≤ 8 in those classes an upper bound on the deficit is three times its size minus the corresponding floor. The two deficit tables in the program give that bound including the trivial 3t at t < 5. No floor is applied to a clipped contact count.

A state consists of an independent set of size s and total deficit δ, and a population of vertices outside it missing it in F. Every restriction of that population still qualifies. The code indexes the populations by nested partial sums, checking the rank over every composition. The prefix has 3s+1 possible deficit totals at each s. State rejection is justified inductively by increasing s or, at the same s, strictly decreasing the population.

1. Reject excess deficit on the independent set. At s = 8 this is the only check. Otherwise sort the remaining deficits decreasingly. Among the first R(3,t) positions an independent t-set exists whenever that many positions are present. Even the last t deficits of this prefix must fit with δ for s+t ≤ 8. Also require acceptance after removing every deficit-zero vertex, if present.
2. For a root of deficit d its neighbours in the population are independent. They avoid the fixed set and thus number at most 13−s. Its degree bound gives at most 10+d. Grow their count vector by classes, within the available counts after removing the root. With the largest deficits first, every prefix up to eight total positions must fit. Once such a prefix fails, every extension contains that violating set. The remainder after deleting the root and all its neighbours must pass with the root adjoined to the fixed set.
3. For every occupied neighbour class of a row there must be a reciprocal row whose counts fit beside it. The actual endpoints of an edge have disjoint open neighbourhoods by triangle-freeness. Synchronous deletion preserves every actual row, including when the two endpoints have the same class. In a support query one can skip a candidate dominated componentwise by a previously stored candidate for that ordered pair. Every fit of the larger vector is also a fit of the smaller one. Repeat to stability.
4. Within each union of classes, minimum internal degrees times class sizes sum to at most twice its number of edges. For order m this is at most m²/2 by Mantel. Across each of seven bipartitions of the classes, the intervals obtained by summing minimum and maximum crossing degrees on each side must intersect because they contain the same edge count.

These are necessary tests. Different successful rows or extrema need not be simultaneously achievable. The independent code generates neighbour vectors locally, uses parallel support rounds and checks all compositions within the total budget without imposing the three initial Ramsey caps. The published array bounds are valid because subsets only decrease counts, s ≤ 7 before terminal return and the original prefix weight is at most 21. Its special test at B = 0 is inactive.

## Comparison and the last-class correction

Using H′ ≤ 105−2B, the numbers of compositions tested are 121,598 and 117,527. Output is byte-identical to `hall/edge110/Weights110.cpp` for both runs, with lines giving H′ and counts of k = 0,1,2,3,≥4.

| B | Profiles by H′ in ascending order | SHA-256 of output |
|---|---|---|
| 2 | 3, 6 at 100 through 101 | `e2c4b0952753b391dd0af9baa365744084f6edbb6b93d9b4bca37ced7cd5d486` |
| 3 | 1, 3, 9, 27, 52, 88, 133 at 93 through 99 | `36bba5efa616ed191b60a9cf45b49698017b402365f18d385394ec0e4a133222` |

Let L count the last class, K = 105−2B−u and R = K−H′. Necessarily R ≥ 0, and R = 0 when L = 0. The total J = Σ(k−3)₊ equals L+R. In the raw lists L+105−2B−H′ is at most one and six respectively. This justifies ignoring partial counts above six in the mixed-vertex dynamic program, since their contributions to L+R cannot decrease as vertices are added.

The cheap-triple argument from `hall/edge111/Order67Hall111.md` works inside F. Suppose 27 vertices have k ≤ 2, including at least six with k ≤ 1. Select an independent triple from the latter by R(3,3). The cheap induced graph has independence number at most seven by the eight-set bound. Consequently each root sees at most seven cheap neighbours, of which at most five are private to that root among the triple, since those private neighbours can be joined to the other two roots. Thus the union of the three cheap neighbourhoods has size at most (21+15)/2 = 18. At least six cheap vertices outside the triple avoid all three, giving a further independent triple. The resulting six have total cost at most nine, impossible for either B. This uses only F-independence and the safe-set floors.

After that exclusion and the two R tests, the remaining profile counts and maxima are checked by assertions. Columns are indexed by u. These counts precede the cost and marked-contact tests.

| B | Quantity | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| 2 | Count | 6 | 3 | 0 | 0 | 0 | 0 | 0 |
| 2 | Maximum J | 1 | 0 | – | – | – | – | – |
| 3 | Count | 228 | 130 | 62 | 28 | 8 | 2 | 0 |
| 3 | Maximum J | 5 | 4 | 3 | 2 | 1 | 0 | – |

Thus u+J ≤ 1 at B = 2 and u+J ≤ 5 at B = 3. For m mixed highs the marked cut c is at most 3m+J. At B = 2 this forces m = 0 by the reduced-host lower bound c ≥ 3m+2 for m positive from `inactive_recurrence/closure43/Peeling.md` and `Tight.md`. These deductions are already implicit in the catalogue tests and do not give separate deletions. The reasoning uses neither E nor X. In applying it to a row, both are carried along, and all other catalogue conditions still apply. No Lean formalisation is claimed.

## Replay

Run from `order67_unified_interval/` with GNU C++17 and assertions enabled.

```sh
set -eu
d=$(mktemp -d integration/round4/weights.XXXXXX)
trap 'rm -rf "$d"' EXIT
g++ -O3 -std=c++17 hall/edge110/Weights110.cpp -o "$d/ref"
g++ -O3 -std=c++17 integration/round4/Recursion110.cpp -o "$d/audit"
for B in 2 3
do
    "$d/ref" "$B" "$((105-2*B))" > "$d/ref.$B"
    "$d/audit" "$B" "$((105-2*B))" > "$d/audit.$B"
    cmp "$d/ref.$B" "$d/audit.$B"
    sha256sum "$d/audit.$B"
done
```
