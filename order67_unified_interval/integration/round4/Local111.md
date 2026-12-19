# Independent arithmetic check for the saturated 111-edge case

Run `python3 -B integration/round4/Local111.py` from `order67_unified_interval` with Python 3.10 or later. Standard output is CSV, one row per choice of N, shape and number of empty rows. All 28 choices have positive gaps. [Graph111.md](Graph111.md) gives the graph hypotheses, reductions and historical inputs. This finite check has no Lean formalisation.

[Local111.py](Local111.py) uses only the [rational prices](../../hall/edge111/Prices.json) and [historical transcript](../../hall/edge111/Replay.txt) as data. The latter is checked after the inequalities have been regenerated. No optimisation solver is needed.

## Enumeration

* For each anchor count, enumerate the enlarged base order and every feasible old singleton count P subject to the [private-group caps](../round3/Private.md). Minimise 3q−P. For exchanges, try every subset of eligible insertion partners. With two degree-eight partners and initial score at most 56, two base additions leave only (score, q, P) = (56, 28, 28). Among the ten inserted hits, let a and b count formerly unhit positions receiving one and two hits, and c count old singletons receiving another hit. Then a+b ≤ 9 by the shared hit and a+2b+c ≤ 10. The only outcome reaching the ten-anchor floor is (75, 37, 36), violating the cap 35.
* Enumerate all triangle-free three-edge bare graphs on six labelled positions, padding with isolates. For each shape compute the possible sums of bare degrees on endpoints of simultaneous double blocks in at most three contacts. The sums, including zero, are {0}, {0,2}, {0,3}, {0,2,3} in the transcript order. The star permits two blocks in one row.
* Construct the matrix of contact links by column types. A column in exactly two links costs one unit of loss. A column in all three costs three. At loss below nine, enumerate counts for those columns and fill in all singleton columns from the degrees. The number of columns used must be at most 25−k. At each contact assign bare spokes to unit intersections, charging once per distinct column. Include the relaxed choices in which one spoke has inconsistent labels across pairs. These choices enlarge the test. The `coherent_keys` count also tracks keys witnessed without this relaxation. Both counts agree in all four shapes. At loss at least nine retain the coarse row with zero gains and no allowance. In units of 1/60, check nonnegativity and the lowest cost for each sorted key list.
* At a centre take t successive transitions, allowing every incident key at every step. Track four counts (ones, twos, flagged zero intersections, twos with a bare endpoint) and the maximum gain. For each such state retain the minimum sum of incidence prices less g/t. The future choices and terminal test depend only on this state. Add the maximum of the gain and the distinct-partner floor once at the end, since the t shares of r/t sum to r. A common multiple of 60 and all price denominators gives exact integer arithmetic. The resulting check counts are in `centre_DP`. Separately multiply truncated geometric series for available categories at each historical threshold, counting multisets that give each terminal pattern. This recovers all published `centre_patterns` counts.

An optional direct comparison of every exterior inequality, including its minimum cost, can be run from the same directory.

```sh
python3 -B - <<'PY'
import runpy
local = runpy.run_path("integration/round4/Local111.py")
limits, _ = local["regenerate"]()
old = runpy.run_path("hall/edge111/Verify.py")
for s, costs in enumerate(limits):
    assert costs == {k: 60*v for k, v in old["edges"](s).items()}
PY
```

## Three sums of the centre inequalities

For every nonnegative solution of j+n₁+n₂+N = 42 and n₁+2n₂+3N = 97, the script uses j empty rows, n₁ ones and n₂ twos. The `gap` column reproduces the historical sum with n₂ copies of coefficient a[5]. The actual sum counts **2n₂** copies because a two-contact row appears at both centres. The code checks a[5] ≥ 0 before dropping n₂ copies. The smallest historical margin is 29/5 − 23/4 = 1/20 at N = 15, star, j = 0. Counting both incidences gives 63/10 there and minimum `full_gap` of 1 over all 28 choices.

A shorter proof is available in `fallback_gap`. At N = 15 use the **N = 16 price vectors and centre rules**. The exterior inequalities are independent of N. The same pair-extension rule holds, and three copies of one two-contact row leave at least six avoiding cheap vertices by the cheap-neighbourhood bound. An independent three there would yield an independent six reaching at most eight actives. Hence multiplicity at most two suffices here, with multiplicity one still enforced for a repeated pair involving a bare endpoint. Use both incidences of every two and the ordinary shape allowances 0, 4, 3, 4. This bypasses the improved two-edge-path allowance and the stronger N = 15 distinct-partner rule. Keep the checked full sums at N = 16, 17.

| N = 15 shape | j = 0 fallback gap | j = 1 fallback gap |
|---|---:|---:|
| Matching | 4 | 40/7 |
| Two-edge path and edge | 1/26 | 137/78 |
| Three-edge path | 107/34 | 171/34 |
| Star | 26/9 | 43/9 |

The fallback minimum is 1/26. All three computations exclude the same saturated instance. They give a single conditional deletion.
