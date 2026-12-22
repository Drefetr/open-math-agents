# Repricing the 25-active support below 42 highs

In the reduced noncolourable branch with 34 ≤ H ≤ 41, the v3 catalogue has 1,376 records with a = 25. Replaying the assignment search and testing the new inequalities leaves **1,128 records, 499 states and 30 groups** on this part. There are no remaining records with H = 41, a = 25 and e = 22. The argument uses the historical inputs of [v3](../round3/v3/README.md). The records are necessary conditions only. In particular e is the induced excess, E the critical-union excess. No single-witness identification is required.

| e | Records in | Records out | Record and X pairs in | Record and X pairs out |
|---|---:|---:|---:|---:|
| 16 | 185 | 184 | 3,909 | 3,879 |
| 18 | 325 | 321 | 6,540 | 6,410 |
| 20 | 414 | 394 | 7,894 | 7,437 |
| 22 | 452 | 229 | 7,934 | 3,394 |
| Total | 1,376 | 1,128 | 26,277 | 21,120 |

## Structural transfer

Use A equal to the full active set. Its exterior Y has 42 positions, including r = 42−H inactive lows and m mixed highs. By [Crossing](../Crossing.md), exactly n = r+m exterior positions have positive marked degree. Inactive lows have at most five bare incidences and ambient degree at least six. Positive marked degrees are at least five since a bipartite marked link would permit signing the spokes, and links are triangle-free. Each mixed high has marked degree at most seven. Use the inherited ambient labels.

The hypotheses in [Saturation](Saturation.md) and [Recursion110](Recursion110.md) hold for the **local** tests below. The support has minimum internal marked degree eight. Y admits a good colouring by definition of the critical union. Even adjoining two members of A gives at most ten lows, too few for a minimal obstruction under [critical transfer](../../critical_transfer/RoundTwo.md). Thus the enlarged comparisons used by the prices still apply. The weighted recursion uses safe sets in the exterior comparison with no need for its members to be high. For B = 2,3 we have e+2B ≤ 28 and e ≤ 22, so the same restoration bounds on independent exterior sets apply. The weight-18 improvement at B = 2 uses the upper bound e ≤ 22. The full argument excluding 111 edges at the all-high endpoint is not imposed in this range.

Write B for the internal bare count, u for total ambient slack on A, K = 125−e−2B−u and c = D−e−u. Let k,j count all and marked contacts at one exterior position. The cost C(k,j) checked by [Prices110.py](Prices110.py) uses all endpoint types with 8 ≤ d ≤ 12, 0 ≤ b ≤ d−8, without restricting their total bare count. Hence

    Σ C(k,j) ≤ M = 19770 + 102B − 660(e+2B) − 450u.

This works also for B > 5. At the baseline, for B ≤ 3 we import N ≥ 15 for the count of k ≥ 3, by [EightThree](../../inactive_recurrence/closure43/EightThree.md). The order below gives the baseline failure reasons in [Support25.csv.gz](Support25.csv.gz).

* **restore** requires K ≥ 100 at B = 2. The proof uses the weighted recursion below.
* **marked** uses M ≥ 1170+max(0,102c−168n) for B ≤ 3. The checker verifies C(k,j) ≥ 78[k≥3]+max(0,36(j−1),102j−168) entry by entry.
* **spokes** excludes B = 3, e = 22, c = 5. Here u = 0 and Crossing gives n = 1. The only positive exterior vertex is an inactive low with exactly five marked neighbours, all in A. The budget forces k = 5 as in Saturation. The fee and distinguished-incidence proof uses only this description of the vertex and the purity of the others. Its high or low classification plays no role.
* **slope78** requires M ≥ 78(K−84) by summing C(k,j) ≥ 78(k−2).
* **peeling** splits c between inactive lows and mixed highs as detailed below.
* **degrees** uses separate mixed and inactive degree ranges.
* **weights** requires a simultaneous clipped contact profile at B = 2 or 3, with signed corrections for positive exterior vertices.

## Extension from the four-bare work

Apply two additional tests from commit `c3e065518a4cc107907596756c83ef8a1992e30f`. Each tests the whole support, including every choice of the three mixed-high counts. The first reason is retained on a row already failing a baseline test.

**restore4** extends every N ≥ 15 reservation below to B = 4. The [restoration of eight labels](../../hall/edge110/round4/four_bare/Restore.md) applies to a 25-set of marked minimum degree eight and at most four internal bare edges in the ambient host. The missed base has safe cap five. Its extension tests use only the safe labels, inherited edge types, internal degrees and the local neighbour-excess bounds. In particular a label may be an inactive low. By this result an independent eight in the exterior comparison costs at least 17, so at most 27 positions can have k ≤ 2 by R(3,8) = 28. Thus N ≥ 15 at B = 4 throughout the reduced range. We do not extend the B = 2,3 profile lists to B = 4.

**sole300** reduces M by 300 in all cost tests if n = r+m = 1. Here H = 41, r = 1 and m = 0. The [modified score](../../hall/edge110/round4/four_bare/Mixed.md) only requires a unique exterior vertex y of positive marked degree. All its marked edges go to A. The other 41 exterior positions are pure. For a safe anchor set, give y score 30 if it sees a nonempty independent subset of anchors and all those contacts are marked, otherwise use the ordinary score. The maximum score increase per new incidence is still 60. Move eligible y into the unhit set. All other singleton groups consist of bare contacts. The comparison on Y and the extra partners at a pure position remains triangle-free since those partners are independent and every exterior position other than y has only bare incidences. An independent choice using y still extends by the retained anchors, since y sees those anchors independently via marked edges. A partner added to a private group misses the old group by bareness, and when it and y are both chosen they are nonadjacent. The same coverage floors and payments therefore apply at the pure positions.

The marked link of y is nonbipartite by reduction and triangle-free by K₄-freeness, so an odd cycle supplies at least five distinct active roots. At each such root, its internal neighbourhood has at least two hits from y, all marked and independent by K₄-freeness. Its contribution drops from 90 to 30, and no other contribution increases. This adds at least 300 to total loss. Because k ≥ j = c ≥ 5 at y, its ordinary cost bound already follows from loss alone. No shared-intersection payment at y is needed. Hence the improvement works with the ordinary C(k,j) bounds in both dynamic programs, independently of the internal bare count or induced excess. All reservations are charged once. The proof for several mixed highs in the all-high setting does not transfer to several positive positions of unrestricted marked degrees.

| Stage | Supports | Support and X pairs | Record and X pairs |
|---|---:|---:|---:|
| v3 assignments | 140,339 | 1,899,503 | 26,277 |
| Baseline | 112,482 | 1,513,446 | 21,227 |
| Add restore4 | 108,412 | 1,448,509 | 21,121 |
| Add sole300 | 108,373 | 1,446,781 | 21,120 |

The last two steps change 63 projected masks and leave the same 1,128 records. This calculation imports no four-bare pure contradiction or individual-witness bound.

## Splitting the marked cut

For any nonempty set S of vertices with marked degrees 5 through 7, the marked cut is at least 3|S|+2 by [Peeling](../../inactive_recurrence/closure43/Peeling.md) and [Tight](../../inactive_recurrence/closure43/Tight.md). If c < 3n+2, some inactive low therefore has marked degree at least eight. At most n−1 of its marked neighbours can lie in Y, forcing at least 9−n marked contacts from inactive lows into A.

Let i be the total number of marked contacts from inactive lows, x = c−i the mixed contacts into A. Require 0 ≤ i ≤ 13r and 0 ≤ x ≤ 7m. The marked cut of all mixed highs is at most x+min(mr,13r−i). For positive m this must reach 3m+2. For m = 1 through 4 require also 5,9,12,15 respectively. Indeed writing T for their sum of marked degrees and h for their internal marked edges, their cut is T−2h and by Peeling at least 10m−T. Averaging gives 5m−h, with h ≤ 0,1,3,5 respectively by simplicity and exclusion of K₄. When B ≤ 4 (B ≤ 3 at baseline) the same split must satisfy

    1170 + max(0,36(x−m),102x−168m) + max(0,36(i−r),102i−168r) ≤ M.

This follows by applying the entrywise bound separately on both classes. The test tries every integer split. For the remaining tests we relax the split again, preserving just the total c.

## Integer dynamic programs

For each of the m mixed highs allow each marked degree p from 5 through 7. For each of the r inactive lows allow every p from 5 through 13. Each has at most n−1 exterior marked neighbours. Try every

    max(0,p+1−n) ≤ j ≤ p,     j ≤ k ≤ j+13−p,

also requiring k ≤ j+5 on inactive lows. The degree choices can differ from those in the v3 assignment. This relaxes the constraints. Every actual assignment has its own choices in both tests, so failure even under this relaxation rules out the entire support regardless of the decomposition m = m5+m6+m7.

For **degrees**, use each rate (s,t) of [Check110](../../hall/edge110/Check110.py). Sum C(k,j)−s(k−2)−t[k≥3] over the n positions, minimizing at fixed total j = c. The other 42−n positions have j = 0 and nonnegative remaining cost. Restore s(K−84) and, if B ≤ 4 (B ≤ 3 at baseline), 15t. Each resulting lower bound must fit M.

For **weights**, extend both [recursions](Recursion110.md) through clipped cost 109−2B, sufficient since e ≥ 16. This gives 237 profiles at B = 2 and 1,689 at B = 3, including any actual contact population in the range. For each profile with clipped cost H′ and L entries of weight four, try R = K−H′ between zero and 9L. Drop profiles with exactly 27 cheap positions of which six or more cost at most one by the same cheap-triple proof. The possible excess L+R over three is bounded by six and ten respectively in the raw lists. The program uses the actual capacities L,R with no truncation.

Charge each position a baseline b(k) of 60,0,0,78 at k = 0,1,2,3 and 270+240(k−4) above three. The total is determined by the clipped profile and R. For each pair (L,R) use the least such total. The baseline is valid alone at j = 0. On the n exceptional positions minimize the **signed** corrections C(k,j)−b(k) subject to total j = c, count of k ≥ 4 at most L and sum of (k−4)₊ at most R. Equivalently recurse on the next vertex and subtract its exact resource use. Choices using the same (j,[k≥4],(k−4)₊) may be merged by minimum. Unreachable states are skipped. No capacity of the cheaper classes and no common realization of the two dynamic programs is assumed. At least one profile plus corrections must fit M.

## Assignment replay and masks

[Reprice.py](Reprice.py) restricts the five layers in [Layer.sha256](../Layer.sha256) to these record keys, active order and excess range. It reindexes family boxes, preserving every coefficient. The packed [Reprice.dat.gz](Reprice.dat.gz) uses the same five-section format as [Fibre42](../../inactive_recurrence/round3/Fibre42.py). The uncompressed digest is checked. From this directory run either command with assertions enabled, GNU C++17 and Python 3.11 or later. The second also regenerates and checks the packed data from the full v3 build.

```bash
python3 -B Reprice.py OUTPUTDIR
python3 -B Reprice.py OUTPUTDIR --layers /path/to/v3-build
```

The program specializes [Fibre.cpp](../Fibre.cpp) using the fixed-X enumeration of Fibre42. It restores the v3 mixed-choice comparisons at fixed m, removes the H = 42 lookup, inserts the verified Hall and crossing lines, and imposes the [v3 diameter prefixes](../round3/v3/Diameter.csv) on the rich interval for each actual B,u,m. As in v3, the same-m dominance preserves feasibility at each B and X. The new tests only need H,e,D,B,u,m. They use no mixed degree decomposition, score, debt or predecessor minimizer. Terminal partner rows start at order 27. Every attained X sets bit X of its support mask. The union for each record before the new tests agrees with its v3 minimum, maximum and near mask.

[Support25.csv.gz](Support25.csv.gz) gives the structural transfer at each (H,E,e,D,aa,u,m), with input, baseline and retained masks and the first failing reason. There are 1,307 masks with holes before transfer, 886 at baseline and 832 after both extensions. A support decision applies uniformly to **every** triple summing to m. The degree-specific H = 42 histograms are handled separately. [Records25.csv](Records25.csv) projects by bitwise union at each full (H,a,E,D,e,j) key. Of the 1,128 retained records, 467 change an endpoint or near mask relative to v3. The [coarser structural deletions](Transfer25.md) overlap these exclusions.

All inferences use the completed reduced host. No a > 25 record or original predecessor is changed by these tests. The historical graph arguments, integer enumerations and assignment search remain outside Lean.
