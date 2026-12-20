# Comparison inputs at 30, 31 and 32 original highs

The original prices fail when the catalogue increments are removed. The first failure here is H30e14, with 44,495 columns. Removing all three increments changes the signed upper numerator from −4,413,034,253 to +593,226,737,828. Its constant term remains −4,413,063,318. The allowance for positive residual coefficients increases from 29,065 to 597,639,801,146. This same price fails under **each** of the eleven weakened inputs. At H32 the selection estimate also fails before pricing. Neither result excludes another proof of the edge floors or a different certificate.

With variant 000, 42 of the 47 retained checks fail. The three full-excess prices and the two tail prices H30e48 and H31e48 stay negative. Among the additional 48 checks, only H31e14W stays negative, conditional on a debt cap whose proof fails. With 112 all 95 match the published logs.

## Scope and files

Use `python3 -B order67_lean/comparisonfloors/Later.py` to check the CSVs. Add `--write` to regenerate. Python 3.10+ and g++ with C++17 are required. The input digest uses all .py, .cpp, .lean and .json files and all Replay.txt logs under `order67_lower33`. Hash the sorted path components in Python Path order, feeding each relative path in POSIX syntax, NUL and the raw per-file SHA-256 digest to SHA-256. The script checks that the three imported comparison modules under the bundled `prior/order67_lower` equal their root counterparts. It uses the published column models and prices. All recalculations use integers. The two deletion programs are parameterised in temporary builds. The script checks the original deletion hashes, verifies every baseline price with its own verifier and matches its output in the corresponding Replay.txt. The finite order-57 link calculation is included. The unrelated link, critical-order and selection censuses are outside this replay.

* `Later.csv` uses a three-digit variant giving increments on 100,109,117 at cap ten and orders 37,38,39. All variants retain the three elementary refinements at (11,47), (12,51), (12,58). Variant 112 is the published input, 000 has no catalogue increments. Each numerator is at scale 10⁸. A price succeeds exactly when corrected = gap + rounding < 0. Positive results diagnose a failed certificate. They give no graph.
* `LaterInputs.csv` records the **112** entries. The C++ self-check rows include scalar bounds at all j, including j=0. Only weighted terminals with j≥1 enter the later deletion proof. For a price, the weighted rows list the possible terminal orders up to the coarse limit e ≥ 14 + 8(j−1), including orders that stronger state constraints may rule out. High-root rows list the union of tested orders in actual columns. Selection and deficiency rows give all degree arguments, including any with slack. The extra weight column is the relevant price or combined multiplier before applying the local formula. A zero indicates an unpriced row. Positive weight alone does not imply that reducing a particular bound changes the verdict. The raw and clipped contact floors from `Order67G11TwentyFiveVerify.floors` are separate local arguments. They do not query the triangle-free edge-count tables.
* `LaterVariants.csv` gives the recomputed T₁₂ slice, degree charges and differences, donor and bipartition constants, pointwise left sides, selected integer slopes (a,b,c) and terminal losses at j=1 through 12, and deletion-table hashes. Array orders increase from zero except g, which starts at one. Each triple means b·h(i)+a·f(i)≥c for all i.

Here the files are grouped by their directory inside `order67_lower33`.

| Prefix or name | Source | Main inventory | After shortcut |
|---|---|---:|---:|
| H30, H31 | Order67Lower32/Order67Excess16/Order67Lower30/Verify.py | 25 | 17 |
| U_ | Upper32.py | 8 | 8 |
| NoFive through HighWidth | Boundary.py | 7 | 7 |
| F_01 through F_50 | Check33.py | 50 | 15 |
| Small, Large, Exterior14 | Order67Lower32/Order67Excess16/Check16.py | additional 3 | 0 |
| Prices14, Prices32 | Order67Lower32/Check32.py | additional 2 | 0 |

In the CSVs, Floor.cpp and AllHigh, All31Simple and All31Light live beside Verify.py. UpperFloor.cpp, AllHigh32.py, BipWidth.cpp and the H32 scripts live at the top level. The bundled Order67Small29.py supplies the propagated rows. Its pure-root sum branch is inactive here. Check33.finite additionally compares the nine literals T₁₂(61−i), i = 0,…,8, against its input array. Outside the separate degree and difference tests, only i = 4 reaches the balanced partition calculation.

The 47 retained prices test 1,864,522 columns. They keep final cases 33–35 and 39–50. The main inventory has 90 later prices before the shortcut. The additional five explicitly audit the alternative 31-high ending, including the exterior corollary. Full-excess prices have no triangle-free floor input. All results after a failed predecessor remain local diagnostics conditional on that price's hypotheses.

## Changed terms in the replay

For each input the script repropagates caps 10 to 13 and recalculates the following quantities. It uses linearity to add the changes to the priced coefficient of **each** affected column, then recomputes each family's maximum positive residual and its multiplicity correction.

1. For terminal order n = 67−j use h(i) = 58i−θ(i), f(i) = 2(i²+T₁₂(n−1−i))−ni. Check all the integer slope candidates from Floor.cpp and UpperFloor.cpp, with r = max ⌈nc/b⌉. The loss is (1336−52j)29−r. Run both full recurrences with these terminal values. The first loss is 12 at 112 and 293 at 000. At H32 upper small, replace the test ceiling 678 by 678 plus the increase in first loss. Check that this is still strictly below the two-step minimum and that all required rows pass the adjusted ceiling. The separate Floor.cpp table is used for the boundary and final checks.
2. At every high-root row recalculate the minimum of 4T₁₂(66−d−i)+16i with its proper range and scaling. This includes the restricted range in All31Light, the factor six and 127 adjustment in All31Simple, and the different drop and first-step rules of Upper32. At H30 the test stops at e = 30. At H31 and in the H32 upper range it stops at e = 46. Summed-root tests are independent of the weighted cut.
3. At order 66 put F(w) = min(f(i)+f(w−i)) and g(w) = F(w−1)−F(w). For every variant g is nonincreasing with minimum 38. Write l = g(18). Replace 760 by 8l+380−F(18) and 684 by 9l+304−F(17). Replace the candidate omission allowance by l+min(l,g(w)), as every low endpoint has width at most 18. The coefficient 126 remains a valid weakening since 2l+(l−38)/2 ≤ 126. Check the 5,000 guard against the changed bonus. Recompute each donor's bare-neighbour term F(u−2)−F(u)−76. In 000, l = 56 and F(18) = 76, giving 752 and 676. The order-57 bipartition score uses C[4] alone because equal parts are required. Its four copies change 1002 to 1002+4(T₁₂(57)−250), giving 990 in 000. All three width rows inherit this change.
4. Selection without slack may use the optimal first terminal r because the penalty θ stays fixed. Replace 546 by 546 plus the change in first loss, including in the 31-high fallback. With slack keep the coefficient of f equal to one, set c = min(h+f) at order 66 and use 546+66(564−c). The degree-thirteen extra per comparison becomes h(13)+f(13)−c. Recompute the fee from the minimum of 4(T₁₂(66−i)−T₁₂(65−i))−36 on the profile interval. All full-array first differences are at least eleven, preserving the active path estimate. The independent previousScore column uses the actual weighted deletion loss even in the slack cases.

The arithmetic does not prove that an arbitrary host supplies legal columns. It assumes the structural lemmas of the relevant manuscript in each price's domain. No output from this script is imported as a Lean theorem.

## Why a change of slope alone cannot fix order 66

Even the individual deletion inequalities on degree counts allow a weighted sum below 66·564 = 37,224 in every weaker variant. The following two records describe the relaxation. Each tuple gives multiplicity, degree and counts of neighbours of degrees nine, ten and eleven. The function `populations()` verifies the incidence balances, parity, scalar edge floor and all local degree-sum caps D ≤ m−T₁₂(65−d).

| Missing increment | Tuples | m | Sum of h |
|---|---|---:|---:|
| 37 or 38 or both | (10,9,5,4,0), (4,9,6,3,0), (52,10,1,9,0) | 323 | 37,156 |
| Only 39, with either 117 or 118 | (18,9,4,4,1), (6,9,4,3,2), (30,10,3,5,2), (6,11,2,6,3), (6,11,3,4,4) | 324 | 37,212 |

For instance, the second record gives neighbour-degree sums 87, 88, 99, 111, 111. The respective upper bounds are 88, 88, 99, 111, 111. The sum of f is nonpositive, so any nonnegative multiple of f added to h still falls short in total. Integrality of the counts does not close the gap. This calculation uses no graph realisability claim. Recovering the target with these inputs requires information beyond this relaxation.

## A replacement at H = 30 without either catalogue

After applying the shortcut at **the initial host only**, discard the obsolete prices of the first four slices at H30. Take T ≥ 27 from the individual witness order floor and e ≥ 18 from the density and path-rank argument of Lower33.lean. This application still needs those hypotheses. In particular, the individual order floor requires the four inputs to original_floor30. No restriction on T at e = 18 beyond 27 ≤ T ≤ 37 is needed. Use only completion among the original highs.

`Later30.py` imports the same locked sources as the sensitivity replay. It sets the comparison arrays to 000 and reruns the weighted Floor.cpp table, leaving every successor premise at its historical value. It never assigns the improved initial lower bounds to a deletion state. It uses the original full-excess price to bound e+m < 103 and the original tail price from e = 48. The four other vectors are in Later30.json.gz, keyed by the inclusive endpoints of the even e interval. A floating-point search proposed the vectors. The replay checks each one with integer arithmetic on the entire relevant column set and with the full rounding allowance. `Later30Inputs.csv` lists the cap-twelve terminal and high-root requirements. Run `python3 -B order67_lean/comparisonfloors/Later30.py` to verify, adding `--write` to regenerate the input list.

The candidate cut columns include every 27 ≤ T ≤ 37, even e in [18,102], T < 2e, and e ≤ D ≤ 5T. The initial coverage check includes all required triples regardless of realisability. It does not establish the graph-to-column implications of Order67Lower30.md. The two historical Table 15 counts, representative catalogues and overlap tests drop out of this price family. The numerical hypotheses from Theorem 2 and Table 5, the elementary improvements, inherited critical inputs including the older order floor for deletion states, contact model, maximal-link checks and weighted deletion proof remain.

| Price | Columns | Corrected numerator |
|---|---:|---:|
| Full excess | 21,419 | −356,232,708 |
| e = 18–20 | 42,143 | −22,252,146,673 |
| e = 22–28 | 45,171 | −16,216,396,581 |
| e = 30–36 | 44,819 | −1,060,787,033 |
| e = 38–46 | 45,732 | −51,537,532,422 |
| e = 48–102 | 65,675 | −222,230,803,298 |

### The extra comparison at e = 30–36

The key change is an averaged first deletion using the argument of All31Simple.md at 30 highs, followed when necessary by a forced deletion. At a high root x write u = rₓ+aₓ. After removing its closed neighbourhood, the internal excess of a nonempty live remainder is at most 36−g(u), with g = 0,8,14,16 for u = 0,1,2,≥3. Delete a vertex of maximum current weighted degree on this remainder. If u ≥ 3 this destroys all witnesses, since the excess would otherwise be at most 20−8 < 14. In all other cases a surviving state has excess e′ ≤ 28 and order t ≥ 24. It has at least 8t−4e′ > 2t designations from the eight and nine rules of StrongerDeletion.md. Some vertex receives at least three. Deleting it forces at least four live losses. The historical strict cut then consumes at least 16 excess, leaving at most twelve. Thus the number z of additional deletions is bounded by one if u ≥ 3 and two otherwise.

Write δᵥ = (5−bᵥ)[v∈A] and Dₓ = D + ∑_{v∼x}(rᵥ−δᵥ). The retained live debt after removing the closed neighbourhood is at most Dₓ. If this live remainder has order t₀ and excess e₀, the maximum width payment is at least 36+(2e₀−4Dₓ)/t₀ by averaging. Since Dₓ ≥ e₀ ≥ 14 and t₀ ≥ 24, six times the payment is at least 223−Dₓ. Each subsequent deletion pays sixteen. The summed-root row therefore uses

    min_z [24 T₁₂(66−dₓ−z) + 96z + 127[z>0]] − Dₓ

in six times the width comparison. At z = 0 the subtraction only weakens the bound. With sᵥ the number of high marked neighbours, ∑ₓDₓ is at most ∑ᵥ[(30−tᵥ)δᵥ + tᵥrᵥ + sᵥ(bᵥ−tᵥ−δᵥ)] by rᵥ ≤ bᵥ−tᵥ. The last term is read in both orientations of the marked-pair columns. This is the additional row named average. Its price is 41,905,745. No new comparison is used at e ≥ 38. The argument requires the strict cut and the eight and nine rules on actual deletion states.
