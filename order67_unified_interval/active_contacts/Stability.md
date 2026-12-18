# Simultaneous deletion and active-contact bounds

## Result for integration

In the **reduced noncolourable** order-67 host with 33 to 43 highs, under the inputs of [Coefficients.md](Coefficients.md) and [Deletion.md](Deletion.md), the pure excess satisfies

```
X ≥ 72.
If X ≤ 75 then E ≥ 38.
If X = 72 then 38 ≤ E ≤ 46 and 28 ≤ a ≤ 30.
```

These are computer-assisted necessary conditions. The signing reduction can increase X and H. The bounds on X refer to the reduced host only. They leave every high count open. The proofs below use integer certificates with graph arguments outside Lean.

| H | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| X at least | 75 | 74 | 73 | 72 | 72 | 72 | 72 | 75 | 77 | 78 | 83 |

| E | 14 | 16 | 18 | 20 | 22 | 24 | 26 | 28 | 30 | 32 | 34 | 36 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| X at least | 76 | 78 | 80 | 82 | 77 | 79 | 82 | 77 | 78 | 79 | 79 | 78 |

At E = 38 through 54 use the additional lower bound X ≥ max(72,49+E/2). The changes in slope reflect changes in the guaranteed size of a deletion hitting every witness. None of the table minima is asserted to be attainable. Use [stability.csv](stability.csv) on the full key (H,a,E) for the stronger individual bounds. An entry 4H+1 excludes that key. The proof treats all D in the imported state table, including those failing previous projection tests.

## How the old equality disappears

The old threshold 67 was an **integer rounding**. There is no implication that all the intermediate inequalities became equalities. At 99c1335 the record-level replay gives the following complete split. A record fixes H,a,E,D,e and the integration selection length j. Expand each possible active degree slack u separately. Each choice gives a specific c = D−e−u and i = (e−E)/2.

| H | a | Records | Choices of u | Fail boundary | Fail prices | X floor on choices clearing boundary |
|---:|---:|---:|---:|---:|---:|---:|
| 36 | 25 | 70 | 321 | 233 | 88 | 77–82 |
| 36 | 26 | 37 | 100 | 90 | 10 | 77–79 |
| 37 | 25 | 52 | 170 | 148 | 22 | 76–78 |
| 37 | 26 | 20 | 27 | 27 | 0 | empty |
| 38 | 25 | 29 | 58 | 56 | 2 | 76 |
| Total | | 208 | 676 | 554 | 122 | |

Every group here has E=14 and every singleton works. All five have three to six inactive lows, hence **c ≥ 10** by [Boundary.md](Boundary.md). For example at H=38 the only two remaining assignments have a=25, D=25, e=14, i=0 and (u,c) equal to (0,11) or (1,10). At H=37 and a=26 even the largest allowed crossing count fails. Across the 122 choices the ranges are 10–19 crossings, at most two extra internal marked edges and D at least 24.

[equality.csv](equality.csv) gives every choice. A zero X_min denotes a failed cut. The hexadecimal histogram_mask indexes [histograms.csv](histograms.csv), giving **exact integer populations** at 10,11,12,13 in the outer histogram test of [FamilyJoin.md](../integration/FamilyJoin.md). Write P,B,C,N for the nested counts. For each allowed N the replay imposes the bounds on B,C−N,B−C, the old P and B,C,N intervals, B+C+N ≥ YMIN, and P+B+C+N=67. There are 1,689 distinct histograms in the union. Each mask uses the original record-level relaxations on the two shortfalls. It can overinclude histograms at a specific u. Bit t of defect_mask means inactive bare shortfall t from five. The boundary_low and boundary_high columns are the old total active boundary interval, distinct from marked c and from clipping. Each cut or price rules out the entire fibre, including all the unresolved incidences in it.

## Common support and critical degrees

If deleting every active vertex individually suffices, every witness spans A. Otherwise a missed witness survives. A spanning witness Q has even excess strictly greater than a/2 by [TenPrice](../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/TenPrice.md). Thus at a=25 or 26 and E=14, **Q=R**. There are zero omitted edges and exactly one witness. The same argument works whenever the spanning floor equals E. For E=14 and a=27 it would give a single critical graph as well, which [Link27.md](Link27.md) excludes independently.

Every edge of R is therefore mandatory in these cases. Deleting any one of its edges or vertices leaves a colourable marked graph. This does not supply a comparison with a deleted edge reclassified as bare. Nor does a good colouring after a vertex deletion give a good extension at that vertex. The two-star tests in [Link27.md](Link27.md) eliminate local possibilities by checking which colourings can block every extension.

For a single critical graph let nᵢ count critical degrees and let ρ be critical triangles minus edges. In addition to n₈ ≥ a−E and ρ ≥ 1 at E=14, one gets

```
505 n₁₀ + 204 n₁₁ + 1400 n₁₂ + 2596 n₁₃ + 312ρ ≤ 1524E − 760a.
```

Indeed use the nonnegative TenPrice slacks and the ten bound of Link27. At degree k ≥ 11 with h heavy neighbours, at most k−h mixed edges each charge at most 276. Light positions have link degree at most four and the other positions at most k−4. A neighbourhood of size k−3 would leave at most one uncut edge by separating that neighbourhood from the remaining three vertices including its centre. Thus the number of triangles is at most the smaller of floor((k−1)²/4)+1 and floor((4k+(k−8)h)/2). Substitution for h=0,...,k gives the stated minima at h=0. In particular at a=25 one has ρ ≤ 7, no thirteen and at most four tens. At a=26 one has ρ ≤ 5, no degree above eleven and at most two tens. In the maximum-nine case the sharper inequality 76a+30ρ ≤ 149E gives ρ ≤ 6 and 3 respectively. These refinements are separate from the price proof.

## Keeping the simultaneous slacks

Use the notation of [Contacts.md](Contacts.md), with p and q measured on the full graph. Keep the identity

```
6a + B⁺ = 11E + F + B⁻ + M + 6ρ + 6J + 4X₁ + 2Y − 4i − 2c
                   + I_A + K_A + Σ_A(Λ−L).
```

Here B⁺ and B⁻ are the sums of 2p times the respective positive and negative parts of b−9. The inactive-low bare and marked incidences are the p and q sums on k=0,b≤5. The AA, AO and OO triangle costs in the matrix use the actual noncritical counts. The column U stores ρ−ρ₀+J, exactly the combination needed by activeRaw. One may split it into two identical columns, keeping the two nonnegative counts separately. The columns iso and clip take I_A and the portion of K_A at large pure outsiders. The four clip columns split that portion by degree. The activeRaw row slack is exactly the rest of K_A plus the sum of the active floor slacks. Equivalently include these two nonnegative columns with coefficient −1 in that row and make it an equality. This retains the distinction between active clipping and floor slack. No numerical values for unobserved graph quantities are inferred from the old masks.

For a given population z and price y let S=10¹⁸, M be the full matrix of rows, b their right sides, f the X objective and r=yM−Sf. For the three non-state families let r* be the larger of zero and their maximum residual and N the corresponding cap. With exactly one selected state s the replay certifies the following slack decomposition.

```
SX − (yb − r_s − Σ N r*) =
 y(Mz−b) + Σ_families [(N−Σ z_i)r* + Σ z_i(r*−r_i)].
```

Every term is nonnegative, including the full weighted comparison and exterior comparison slacks. At equality with the rational price all positively priced rows must be tight, and every used non-state column must maximise the padded residual in its family. At an integer target the right side must fit the remaining numerator. At 67 that numerator is already negative for a supplied price on every surviving choice. Thus there are no realised equality profiles to which additional forced local values could be assigned. The exact residuals and allowances are returned by Ledger.price. [ledger.py](ledger.py) checks the split identity on 66,431 vertex columns and the twelve separate triangle and loss terms. For physical counts use audit with both rank surplus and J supplied separately. The per-vertex raw coefficient differs from the balance by 16 times the bare matching row plus 18 times the marked matching row. Both vanish after summation. For example an extra unit of activeRaw slack costs its actual multiplier in this identity. The proof never minimises B⁻, clipping and deletion costs on separate, incompatible populations.

## Added rows and coefficients

The older vertex tag is (d,b,k,p,q,target). When splitting a vertex among the four possible pure target degrees, use the affine simplex weights described in Coefficients.md. All new vertex costs are independent of target. The local data therefore keep the same joint meaning. [stability_rows.py](stability_rows.py) regenerates the following rows in addition to the original matrix.

* **allj and outj** use [Weighted.md](Weighted.md) and [Exterior.md](Exterior.md). Sum the neighbourhood comparison slacks over every surviving vertex, or only over the unchanged exterior. The new payment uses the number of deleted active non-neighbours of each pure vertex. Its exact lower charge is subtracted in each of these two separate inequalities. E₀=14 suffices throughout. Every deletion size priced is at least delete_count(a,E). No agreement between colourings or subtraction of one inequality from another is assumed.
* **mixed32 and small32** apply [the small-link rank bound](../inactive_recurrence/Rank.md) to the mixed highs alone and to all inactive vertices with h in 5–7 respectively. Charge the actual q crossings to A at rates 32,35,40 and the other possible crossings at 40, using the h−q stubs on the complementary inactive vertices. Subtract 32 times the local debt 5,4,1.
* **adaptive** applies the adaptive cut at the end of the same rank proof. Spend 10 per actual marked crossing. For inactive vertices at h=5,...,13 use charges −40,−32,−8,24,68,96,110,120,130. Subtract a further 2q at fives and q at sixes. These are guaranteed crossings to A, even when the larger cut changes. The charges use actual h, with the cases 9 and 10 covered whether moved or left out.
* **boundary and few** take the lower bound on c and upper bound on mixed highs separately for each case in cases(L), where L=67−H−a. With r positive exterior vertices the mixed count is r−L. Split r=0,1,2,≥3 when applicable. At r≥3 apply the ten threshold only for L≤6. A price on few in an unrestricted case uses the trivial mixed cap H. The weakest case is taken after maximising over prices in each case. If c is supplied, discard incompatible cases and substitute actual c.

The family mass caps 67,67,50000 are unchanged from Coefficients.md. Use the true D-state column before minimising over D. The integer proof in [stability.py](stability.py) validates all signs, rounding and state costs from [Stability.json](Stability.json). The search used floating LP only for discovering prices. Large or infeasible search objectives confer no special status. An exclusion still requires the checked integer inequality.

## H=43 and agent interfaces

At a=24, read E=20,22,24 separately. The new floors are **83,85,87**. The [detailed table](pressure43.csv) strengthens all 195 integrated records on 103 distinct (H,a,E,D) states. Each row uses the exact marked cut for each allowed active slack bit and takes the least resulting floor. The old ceiling survives in every record. With no inactive lows, the four crossing regimes allow at most 0,1,2 or an unrestricted number of mixed highs respectively at thresholds 0,5,9,10.

For pure-neighbourhood calculations use charge(a,j,b,p,E) in [weighted_cost.py](weighted_cost.py). For deletion and selection use both compare coefficients in stability_rows.py, with the original degree data and guaranteed hitting size. For integration use the maximum of the existing lower bound and the stability row, keeping the same H,a,E. The hitting_size column is a sufficient size for **every** subset. The j column of the integration is a selected sequence length. A smaller selected j does not authorise the all-subsets rows at that j.

## Intersection at the integration baseline

764 integer price vectors improve 869 of the 1,165 fixed-excess bounds and weaken none. With the additional Link27 exclusion and the marked cut test, the 99c1335 calculation goes from 17,415 to **11,052 states**, from 692 to **576 groups**, and from 147,876 to **86,416 records**. Of these states 1,249 still pass the original-33 predecessor test. At H=33 this leaves 93 states, E ≤ 22 and X ≥ 78. At H=40 it gives X ≥ 76. The other high-count minima agree with the first table.

For X=72 the intersection leaves just the following eight group keys. These are further necessary conditions, without any examples of realisations.

| H | (a,E) |
|---:|---|
| 36 | (29,42), (30,42) |
| 37 | (29,42), (29,44) |
| 38 | (29,44), (29,46) |
| 39 | (28,44), (28,46) |

In particular there are at most two inactive lows here. At H=39 there are none. These are regimes where the small exterior exceptions in Boundary.md matter. Applying the ten-crossing threshold unconditionally would discard cases without proof.

## Replay

Run from this directory, with Python 3.11 or later, g++ supporting C++17 and assertions enabled. The first five commands check the new crossing and price proof, under the prior graph inputs. The sixth checks the independent critical-link result. The last two use the final.jsonl produced by the [baseline integration](../README.md) at 99c1335919996baa3dd5d9b40fdd51cc6259b2f1, before the family filter. Supply that pathname as the argument.

```sh
python3 -B ledger.py
python3 -B small_boundary.py
python3 -B weighted_cost.py
python3 -B exterior.py
python3 -B stability.py
python3 -B link27.py
python3 -B equality.py "$d/final.jsonl"
python3 -B stability_join.py "$d/final.jsonl"
```

The last replay compares [stability_join.csv](stability_join.csv) on the baseline records. It applies the earlier integration filters with the new fixed-E floors, discards (a,E)=(27,14) by Link27, and removes impossible c bits before recomputing the family test. The mixed cap is an upper bound only. The family test still uses the outer inactive defect mask. No claim is made that all survivors are simultaneously feasible.
