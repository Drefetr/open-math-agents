# Integer certificates for order 67

**Checked result.** The kernel rules out a nonnegative internal bare count for each of the 65 supplied H38 host placements, under the incidence systems and initial cap in `H38.Supports`. It checks all five price vectors, the minima on 84,971 projected column occurrences, the maxima needed on the placement side via pointwise inequalities, and every cap transition. The exact public endpoints are `H38.table_exclusion` and `H38.exclude_with_tables` in [Full.lean](Full.lean). The latter takes an explicit graph-to-placement theorem.

**Open boundary.** No Lean exclusion of h = 38 follows yet. The real graph must give one of these placements, obey the rows, and use only enumerated columns. Earlier projections and the LINK128 and LINK129 witness arguments are separate obligations. There is no use of an H39 result. A historical Round 17 input is mirrored in the H39 directory.

## Interface for Lean 02

Use namespace `Erdos151.Order67.Certificates`. The only external import is Lean's `Init`. All signatures and transitive axiom reports are in [Consumer.md](Consumer.md).

* Import `order67_lean.certificates.Core` for [Core.lean](Core.lean). Use `Row n` with `a : Fin n → Int` and `b : Int` for a closed half-space. `Feasible rows x` means every row holds on that same integer assignment. An affine constant on the left is moved to the right.
* `check rows weights goal` matches the two lists exactly, rejects every negative weight and compares the combined coefficients at every index. RHS slack is allowed only in the direction `combined.b ≤ goal.b`. The assignment is unrestricted. Encode a sign premise explicitly, for example `-xᵢ ≤ 0`. For an equality use both orientations via `equality_rows`. The nonnegative weights on the two orientations can represent a signed equality multiplier.
* `refute` uses the target `0 ≤ -1`. The proof `refute_sound` gives false at any feasible assignment. `floor_bound` takes a strictly positive integer denominator and works for either sign of the numerator.
* Import `order67_lean.certificates.Coverage` for `covers_sound` on supplied keys, `exclude_of_coverage` for an arbitrary realization predicate, or `exclude_checked` for a finite list of systems with case-dependent dimensions. The latter needs both a representation theorem for eligible inputs and a successful check of every listed contradiction.

```lean
theorem check_sound {n : Nat} {rows : List (Row n)} {weights : List Int} {goal : Row n}
    (ok : check rows weights goal = true) {x : Coeff n} (hx : Feasible rows x) :
    dot goal.a x ≤ goal.b
```

[Example.lean](Example.lean) derives x ≤ 2 from 2x − y ≤ 3 and 3y ≤ 6 with weights 3 and 1, then demonstrates a contradiction. [Negative.lean](Negative.lean) checks changed weights, coefficients, RHS, wrong lengths, a negative multiplier with an otherwise exact match, a missing sign premise, positive lower-row pricing, invalid sparse indices and excess words. A wrong coefficient dimension fails at elaboration. Zero does not pass a strict contradiction. The H38 tests also change a minimum, a numerator, a multiplier and a covered bit.

## First named certificate

[HOST28](../../order67_unified_interval/by_high/H38/spanning/README.md#exact-arithmetic-and-residual), mixed placement, has record `(h,a,E,D,e,j) = (38,29,28,33,28,1)` and X = 101. The sole set bit is 2¹⁰¹. The placement `(e,D,X,m,c,T,Wcap)` is `(28,33,101,1,5,5,1378)`, with Vcap = 510 and B = 22. The zero-based JSON path is `Prices.json.gz[1][2][0]`. There are 597 prices, with 351 signed equality prices. The attaining column is number 12959, zero based after the equality header, type Y(13,4).

The direction convention comes from [Host.py](../../order67_unified_interval/by_high/H38/spanning/Host.py) and [Replay.price](../../order67_unified_interval/by_high/H38/spanning/Replay.py). Equality rows have free prices. All other rows have incidence sum **at least** their RHS and price λ ≤ 0. [Sparse.upper](Sparse.lean) proves the weighted upper bound by linearity of the sparse evaluator and the sign check. No host price vector is passed to `check` as inequality weights.

Let b be the actual count B₀ of bare edges in C. Clear any rational interpolation with one positive integer q. A list of column codes repeats a column once per unit of cleared mass. N is its length, P is its total price before the objective, and the total objective entry is −2bq. With S = 10¹³, each column f has λ·f + S f[B] ≥ ℓ. For a fixed placement r write R = λ·r. [Host.lean](Host.lean) uses variables (P,N,bq,q) and the following three rows.

| Premise | Oriented row | Multiplier |
|---|---|---:|
| Signed incidence sum | P − Rq ≤ 0 | 1 |
| Sum of column floors | −P + ℓN + 2S(bq) ≤ 0 | 1 |
| Mass bound | N − 20000q ≤ 0 | −ℓ |

The checker proves 2S(bq) − upper·q ≤ 0. `adjusted` cancels q and applies Euclidean floor division. The mixed values are R = −752414088413696256, ℓ = −290560 and upper = R − 20000ℓ = **−752414082602496256**. Dividing by 20000000000000 gives **−37621**, remainder **5917397503744**. At b = 0 the numerator already misses feasibility by 752414082602496256. [Mixed.lean](Mixed.lean) independently closes the four-variable system by adding −bq ≤ 0 and −q ≤ −1 with multipliers 20000000000000 and 752414082602496256. This exercises `refute_sound` on the actual price arithmetic.

[Root.lean](Root.lean) verifies a constituent of the attaining column. The comparison has N = 53, k = 26, β = 100 and slope 41. The two local floors are 367200 and 310000. Their weighted sum divided by 82 gives 218502 with remainder 36. `Root.comparison` proves this lower bound from the tabulated degree pairs, the degree sum and the neighbourhood inequality. As p = 4 > m = 1 the direct charge gives 1000·1378 + 200·510 − 4·218502 = 605992. `Root.coefficient` checks this value and the signed price −7329918824398 at row 557 in the actual data. The proof needs only this slope.

## Five prices and exact coverage

| Step | e | m | Placements | Wcap | Vcap | Input B | Columns | ℓ | Adjusted upper | Next B |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| first | 28 | 0 | 46 | 1400 | 494 | 14 | 15406 | −372915 | 130045756125337 | 6 |
| second | 28 | 0 | 46 | 1400 | 494 | 6 | 15406 | −193432 | 54336389034070 | 2 |
| third | 28 | 0 | 46 | 1400 | 494 | 2 | 15406 | −272158 | −45892810661352320 | −2295 |
| mixed | 28 | 1 | 1 | 1378 | 510 | 22 | 23347 | −290560 | −752414082602496256 | −37621 |
| top | 30 | 0 | 18 | 1394 | 492 | 14 | 15406 | −329324 | −35787851650772832 | −1790 |

[H38.lean](H38.lean) checks the width caps, price implication, exact rounded output, next input and strict termination for each point. The same b must work at successive caps. The cleared incidence list can change. `live_iff` proves that the 128-bit scan is exact using a checked upper bound on each mask. `point_for_bit` joins all **9 records, 83 record/X pairs** to the **65 placements** on (e,D,X). For (38,29,28,29,28,1), X = 104 and 108 are present while 105–107 are absent. A matching key alone does not identify the real graph's refinement.

[Blocks.lean](Blocks.lean) requires a kernel proof for each generated block. `Full.lean` proves every listed code satisfies the lower bound and each attaining code belongs to the corresponding list. The count is of occurrences, since projecting away unpriced rows can make distinct columns equal. No count alone implies completeness.

## Data format and provenance

The isolated checkout began at `ccec556ccccc8a97c5959b612277de6b773c6dda`. The spanning publication is `574e6dc58c2f6cc1bc6a0ee7208b7dd212692de5`. Its inputs are unchanged from comparison `d9995555a61d1c5cf8ebc093d3e559b0aa1556c7`. [sources.sha256](sources.sha256) pins replay and data bytes relative to `order67_unified_interval/`. [generated.sha256](generated.sha256) pins [Data.lean](Data.lean), five generated Lean modules and the five row maps.

[Extract.py](Extract.py) runs the published `Replay.host(False)`, including the independent scalar minima, without rewriting research. It verifies the ledger counts 31072 → 6100 → 5319 → 619 → 0 and the final labels LINK128 359, LINK129 177, HOST28 47 and HOST30 36. This is a **computational** replay of the host and accounting. No C++ witness search, path replay or optimisation was run. The proof checker never reads a file for data. Lean checks the generated literals with ordinary kernel reduction.

1. Each row map is a zero-based JSON list of (key, direction, price). The first nine equalities are A, M, Y, e, D, x, T, u, ext with RHS (29,m,38−m,e+c,D,X,T,D−e−c,T+c+e). Include x even if priced zero. Append remaining priced equalities, then priced lower bounds, preserving the source order within each class. These rows have zero RHS. Row n is the objective B with rate S. The ordinary price of B vanishes on these cards.
2. A `Card` records e, m, Wcap, Vcap, input cap, next cap, column count, minimum, adjusted numerator, row count n, equality count, packed prices and an attaining column. Price i occupies bits 64i through 64i+63, biased by 2⁶³. All arithmetic on decoded values uses `Int`.
3. In a projected column each nonzero term is one 32-bit word, low ten bits for the index, upper 22 for its coefficient biased by 2²⁰. The first term is least significant. At most 13 words and indices 0 through n are accepted. Blocks of up to 32 columns prefix each column with its four-bit word count. Python checks both packing round trips and direct dot products. Lean checks the actual decoded data. JSON labels, source correspondence and the graph meaning of each row are external to this encoding.

## Reproduction

Use the repository root, LF files, Python 3.11+ and Lean 4.33.1. The Linux binary reported commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The manifest at [Lean 01](../build/dependency_manifest.json), commit `f8fba8eb797d39ce1c1cea4726fae7c23b070d92`, records Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Those projects and their objects are unnecessary here. No Lake or broad rebuild is involved.

```bash
python3 -B order67_lean/certificates/Verify.py
python3 -B order67_lean/certificates/Verify.py --replay
python3 -B order67_lean/certificates/Verify.py --full
```

Pass `--lean /absolute/path/to/lean` to select the binary. The first command uses committed data only. The second also checks every input hash, runs the host replay and requires byte equality with regenerated data. The last additionally generates all column modules and row maps, verifies their hashes, compiles them and `Full`, and runs the 42-declaration consumer. Use `--out` with a new directory outside the checkout to retain all generated sources, logs, objects and `Consumer.lean`. Otherwise the temporary directory is removed. Only `Extract.py --write` regenerates the tracked data.

For a single module use a private `LEAN_PATH` containing only the matching objects. For example, with the root as working directory and an empty output path, run the following.

```bash
export LEAN_PATH="$(mktemp -d)"
d=order67_lean/certificates
mkdir -p "$LEAN_PATH/$d"
for m in Core Coverage Example Sparse Host Blocks Data Mixed Root H38 Negative
do
  lean -j1 -DElab.async=false -o "$LEAN_PATH/$d/$m.olean" "$d/$m.lean" || exit 1
done
```

For `Full`, generate with `python3 -B "$d/Extract.py" --full "$LEAN_PATH"`. Compile the five `Columns*.lean` files from that directory with the same flags, then compile `$d/Full.lean` from the root. [Verify.py](Verify.py) gives the exact argument lists and creates a separate consumer with `#check` and `#print axioms`.

## Measurements

On Linux x86-64 with Python 3.12.16, the focused run with a fresh private output tree took 9.852 seconds summed over 12 Lean processes, including its consumer. The following are per-process measurements with previously compiled imports. RSS includes the Lean runtime. The larger optional column tables were run separately, in serial.

| Module | Source bytes | Seconds | Peak RSS in KiB |
|---|---:|---:|---:|
| Core | 4469 | 0.882 | 487404 |
| Example | 1089 | 0.461 | 481756 |
| Data | 41407 | 0.928 | 485604 |
| Mixed | 1904 | 0.614 | 495564 |
| Root | 2521 | 0.611 | 484296 |
| H38 | 4376 | 2.507 | 600096 |
| Negative | 2407 | 0.448 | 477128 |
| Five generated modules combined | 3592462 | 278.002 | 592840 maximum |
| Full | 3013 | 1.116 | 512300 |
| Full consumer | 2503 | 0.432 | 473760 |

The two independent output trees gave byte-identical [consumer reports](Consumer.md) after checking the extra root lemma in both. The raw 42-declaration output has SHA-256 `b93e1ad8e92b8f3186fd13e7ddebed430fadd7b36dad1bd68053c052de4cac14`. The optional column source is generated privately so its size does not burden a core-only deployment.

## Next interval agent

1. Name the graph domain and a precise key. Separate the upstream function H(67) = 14 from original and reduced high counts h₀ and h. For a direct affine cut encode oriented rows, signs and the target independently of proposed weights. Prove `Feasible` from your hypotheses, then apply `check_sound` or `refute_sound`.
2. For a price over columns, specify the row ledger before importing a price. Prove each genuine column has an enumerated representative with the same projected entries, or give rational interpolation preserving rows, objective and mass. Separately verify every enumerated column's bound. Use [Sparse.lean](Sparse.lean) for the signed row theorem. Change the encoding if its dimensions or coefficient ranges do not fit.
3. Prove the graph gives an actual key and refinement, preserving holes. Use `exclude_checked` or `exclude_of_coverage`. Keep the table coverage proof separate from the bridge and prove every chain starts at a valid cap. Rerun mutation tests and the independent consumer.

## Remaining H38 obligations

* Start from the completed reduced host in [Lean 03](../reduction/README.md), commit `ffdf9d65a5fc162fb5ead5e88f34303a2ec76d5c`. Its graph and witness adapters, rank, degree and triangle-free comparison inputs still need to be connected. Lean 03 uses T = a + E. Here `Point.t` is the total marked degree of mixed highs. The code's `Card.u` is Wcap, distinct from union edge count U and slack u.
* Prove preservation through the common projection, the earlier H38, active28 and overlap reductions, the spanning witness floor M ≥ 130 and the disjoint LINK removals. Obtain the real common placement, with all 29 lows active, correct width bounds, congruence and the actual count b satisfying 0 ≤ b ≤ 14 + 8m from Hall and mixed degree. The [manuscript](../../order67_unified_interval/manuscript/README.md) at `bd9c7a0ac9577257973b29418b2b5f2ba8caedf6` describes those dependencies.
* Prove each incidence constraint used by `Sparse.Matches` from vertex, edge, clipping and private incidences. Prove endpoint balances, both diagonal contributions, link supply, contact floors, orientation, triangle rank, seed savings, local, diameter, restoration, conflict, zero and group inequalities. Prove comparison deletion costs, Ramsey floors, tangent, rebate and all integer rounding claims used in constructing the column entries. `Root.comparison` handles one conditional fee. The other column coefficients are inputs to this checker.
* For each reached B, establish simultaneous enumeration of all valid vertex, private, clipping, cross and edge types including intermediate link values. Match their projected row indices to the emitted maps and prove the corresponding codes are `Listed`. Supply one common denominator q > 0, mass at most 20000q and objective −2bq for that system. This establishes `Supports enumerated p b`. The next concrete adapter is the mixed Y(13,4) incidence at row 557, using the two actual comparisons to instantiate `Root.comparison`, then proving the full projected column identity.
* With those hypotheses supplied, apply `H38.exclude_with_tables`. No further sign, minimum, RHS, rounding or chain check is required for these five encoded systems.
