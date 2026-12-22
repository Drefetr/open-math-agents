# Joint catalogue v3 · critical transfer

**6,011 reduced states in 367 groups and 35,723 records remain.** Relative to the original Hall replay this removes 540 states, 23 groups and 3,779 records. The noncolourable intervals remain **34–42 reduced** and **33–42 original** under the historical inputs. The colourable comparison is unchanged. The computation establishes necessary conditions. It does not establish the existence of any obstruction.

| Reduced test | States (H,a,E,D) | Groups (H,a,E) | Records (H,a,E,D,e,j) |
|---|---:|---:|---:|
| Hall caps | 6,551 | 390 | 39,502 |
| [v1](../README.md) with all 95 prices | 6,460 | 388 | 38,190 |
| [v2](../v2/README.md) with the 112-edge ceiling and prefix test | 6,245 | 377 | 36,890 |
| Also 111 edges at a=25 | 6,160 | 370 | 36,329 |
| All contacts and 42-high masks | 6,076 | 370 | 36,089 |
| Also the order-31 star argument | **6,011** | **367** | **35,723** |

| Reduced H | States | Groups | Records | X range | E at most |
|---:|---:|---:|---:|---:|---:|
| 34 | 253 | 29 | 775 | 77–99 | 48 |
| 35 | 559 | 60 | 2,232 | 77–103 | 52 |
| 36 | 883 | 74 | 4,488 | 77–109 | 52 |
| 37 | 1,058 | 69 | 6,712 | 77–115 | 52 |
| 38 | 1,053 | 55 | 7,907 | 77–119 | 48 |
| 39 | 930 | 38 | 6,781 | 79–125 | 42 |
| 40 | 715 | 25 | 4,455 | 79–131 | 38 |
| 41 | 438 | 13 | 2,117 | 79–135 | 32 |
| 42 | 122 | 4 | 256 | 79–139 | 22 |

**Reduced conclusion.** The minimum X=77 still occurs on 35 states, 15 groups and 92 records in this projection. At H=42 the X minima for E=16,18,20,22 are 79,81,83,87. Equality X−E=63 occurs only at (E,e,D) in {(16,16,16), (16,16,17), (16,18,18), (18,18,18), (20,20,20)}. There are twelve mixed-degree histograms at these five values. At E=22 the minimum X=87 requires e=D=22, u=m=0 and exactly two internal bare edges. Higher X still needs to be excluded. A proof of X−E≤62 would suffice at 42 highs. No such bound is assumed.

**Original conclusion.** At H₀=33 the 119 open triples become **92**, all with 26≤a≤31 and 16≤E≤e₀≤20. Each orientation has 136 successor states at H=35–41. X₀≥41 is an original floor. Both completed X values are at least 79. The [53,860 paired routes](Paired3.csv.gz) include 42,741 with c=0, covering every remaining original ID. No positive-cut-only argument can close any of these parents in this relaxation.

## The 111-edge ceiling

The preceding calculation is [v2](../v2/README.md) at ab9d4d5980ba65b2515d6bbe4bbdf236b1a1ca71, including [Agent 3](../../../pure_neighbourhoods/round3/Contact.md) and the [v1 ledger](../Dependencies.md). At cd64c057e23318c2c8f2a463bd1a910a46d6cfbb [Agent 1](../../../critical_transfer/round3/README.md) strengthens the ceiling to **111 internal marked edges** on a 25-set with internal marked minimum degree at least eight, under the historical order-67 hypotheses. At active order a=25 this gives E≤e≤22. At larger a this only caps an eligible 25-set. No step bounds the entire larger union by 111.

Intersecting [Removed.csv](../../../critical_transfer/round3/Removed.csv) with v1 gives 6,200 states, 370 groups and 36,398 records. The same intersection with v2 leaves 6,160 states, 370 groups and 36,329 records. The reasons for removal overlap. A union need not be an individual minimal witness even if e=E. The [single-witness cascade](../../../critical_transfer/round3/Cascade.md) therefore stays separate. The displayed populations at a=25 pass its 259-entry survivor list even at their full E. This is a compatibility check only.

## New deduction at 111 edges

For each exterior vertex y count all its contacts k(y) into the 25-set. Write b=aa, K=125−e−u−2b, k₀ for the count with no contacts, N for the count with at least three contacts and J for the sum of (k(y)−3)₊. This N is local to the proof. The catalogue uses N for a pure degree count. Use the [contact recurrence](../../../pure_neighbourhoods/round3/Contact.md), [Seven](../../../critical_transfer/round3/Seven.md) and [TwoBare](../../../critical_transfer/round3/TwoBare.md).

| b | Independent five | Six | Seven | Eight | Max count at k≤2 | Retained clipped histograms |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 7 | 11 | 15 | 18 | 22 | 1,681 |
| 1 | 6 | 11 | 14 | 18 | 22 | 1,247 |
| 2 | 5 | 10 | 14 | 17 | 27 | 2,729 |

The four costs are lower bounds on the total contacts of independent sets in the triangle-free exterior comparison. Clip at four only for lower bounds. The C++ and Python recurrences give identical histogram sets up through clipped K≤109−2b, covering e≥16. At b=0 keep the triple restriction from v2. At b=2 discard precisely the four histograms in [Two.csv](../../../critical_transfer/round3/Two.csv). The [proof](../../../critical_transfer/round3/Two.md) eliminates them by common neighbourhood constraints using only the classes at costs one through three. The ceiling 97 is used to find those four rows. The proof still eliminates the same rows when a clipped high entry has actual cost above four.

For each candidate K at least the clipped sum, the excess over that sum must be supported at a clipped high entry. J equals the count of those entries plus that excess. For b≤3 impose [Bare, equation (1)](../../../critical_transfer/round3/Bare.md)

    660(e+2b) + 450u + 60k₀ + 78N + 72J ≤ 19770 + 120b.

In this first step at b=3 we use just N≥15 and omit k₀ and J. At b>3 the extra price is absent. At b≤2 take the [prefix minima](Bounds.csv) for each (b,e,K) as in v2. Their minimum K at e=22 is 102, 100 and 97 for b=0,1,2 respectively. Missing triples are rejected. The bounds reprice each rich interval inside the search, preserving the [same-m dominance](../v2/README.md). All a=25 extrema and near bits are regenerated from the original input.

**Consequently at e=22, u≤2. Equality requires b=2 and K=97.** For b≤1 the table gives u≤1. For b=2 and K≤97 the four excluded rows and the eight floor give N≥20. Then 660·26+450·3+78·20=20,070 would exceed 20,010. At u=2 there remains only

    10k₀ + 13(N−20) + 12J ≤ 65.

For b=3 the price with N≥15 forces u≤1. For b≥4 the preliminary price 607(e+2b)+397u≤17807+200b forces b=4 and u≤1. Thus the same slack conclusion applies to the induced support of an individual 111-edge witness under these hypotheses. [Slack.lean](Slack.lean) proves these arithmetic implications conditional on the indicated inputs.

## Applying the diameter test throughout the reduced interval

[Agent 2](../../../inactive_recurrence/round3/README.md) at c226e68f8d9a16475ff3fdffeb88b78c87e17cc3 gives stronger local floors. The [recurrence](../../../inactive_recurrence/round3/Recurrence.md) uses costs (7,12,15,19), (6,11,15,18), (6,10,14,17), (5,9,11,17) at b=0,1,2,3 respectively. Its local part extends from H=42 to every reduced host with a=25 for the following reasons.

* The safe-set bounds in Restore67, Bare7, Restore8 and RestoreExtra depend on the 25-set and its ambient labels. For b≤3 the full internal excess e+2b≤28 is within the required 30. The internal degree bound twelve is inherited from [RestoreOne](../../../inactive_recurrence/closure43/RestoreOne.md). The comparison only needs a good exterior colouring, which holds off the critical support.
* The [completion argument](../../MiddleAudit.md) gives diameter at most two. Since an open neighbourhood is safe, degrees are at most thirteen and 66≤13d gives minimum degree six even for inactive lows. For a vertex of contact number v=0,1 each direct contact covers at most thirteen active positions at distance at most two. Its exterior neighbours must thus contribute at least 25−13v contacts. Those neighbours form a safe set. Removing the actual neighbourhood leaves comparison nonneighbours, so the prefix recursion is still necessary. No step of this test requires all exterior vertices to be high.
* Start with the 16,655 passing (b,K,histogram) rows before the price test. For b≤2 intersect the actual clipped histograms with the 1,572 [weighted profiles](../../../active_contacts/round3/Weighted.md) of Agent 4 at e7c4f8cc9d76066632cd8d687450b575134d5fa7. This profile check is independent of exterior purity. Apply the full price including k₀ and J also at b=3. Recompute [prefix bounds](Diameter.csv) as before. For b≤2 every candidate passes the previous lower bounds. At b>3 the v1 rules still apply within the new e cap.

**At a=25, e=22 in the reduced host one has 2≤b≤4 and u≤1.** The new K minima are 104,101,98,89 for b=0,1,2,3 before pricing. Since K=103−2b−u, this excludes b=0 and proves the slack assertions for b=1,2. The previous arithmetic covers the other cases. The stronger weighted clipped minima 104,102,98 for b=0,1,2 then rule out b=1 too. The weighted proof applies even without diameter under its stated assumptions. Slack.lean checks the intermediate diameter implication and [Bounds.lean](../../../active_contacts/round3/Bounds.lean) checks the weighted consequence.

## Joining the exact X sets at H=42

Only at H=42 use the additional [residual masks](../../../inactive_recurrence/round3/Residual.csv.gz). These impose the specialised high and mixed conditions, beyond the local diameter argument. Of 24,454 input histograms, 491 have holes in their X ranges. Intersect with [Agent 4’s support prices](../../../active_contacts/round3/Upper.md) on (E,e,D,b,u,c,m), where m=m5+m6+m7. A set bit must lie between max(Xmin,cutMin) and min(Xmax,scalar,hist). This retains 16,984 histograms and 365,431 histogram and X pairs before the new prefix intervals. The upper prices assume every exterior vertex is high and are confined to H=42.

[Transfer.py](Transfer.py) removes both mixed dominance steps here and retains every triple (m5,m6,m7). At r=0 inactive slack and defect vanish. For each actual (E,e,D,b,u,m5,m6,m7) test the bit for X in that row before accepting the candidate rich interval. At other H same-m dominance remains valid because only the size r+m of the support is used. The contact join on retained records before the star test compared to v2 raises 813 X minima and lowers 307 maxima. The near masks are recomputed independently of these two searches.

[Lift.py](Lift.py) checks this intersection in the opposite order. Starting from the five verified layers, it fits the prefix intervals to each histogram and X, using the specialist's exhaustive enumeration. The downstream costs are nondecreasing in rich. It then intersects each resulting X mask with the independently reconstructed support interval and the original specialist mask, which already enforces the order-25 Hall and crossing prices for this b,u,c. At this order no terminal partner price applies. The union of the retained masks agrees bit for bit with an independent fixed-X query at every surviving key.

| E | States | Records | Histograms | Histogram and X pairs | Minimum X |
|---:|---:|---:|---:|---:|---:|
| 16 | 42 | 125 | 12,802 | 265,735 | 79 |
| 18 | 39 | 81 | 3,244 | 72,575 | 81 |
| 20 | 32 | 41 | 457 | 11,537 | 83 |
| 22 | 9 | 9 | 15 | 452 | 87 |
| All | 122 | 256 | 16,518 | 350,299 | 79 |

Relative to the intersection of the two specialists, the prefix check removes 466 histograms and 15,132 pairs. Projecting away the histogram leaves 8,181 of 8,182 (E,e,D,X) tuples. Only (18,18,30,83) disappears, raising that minimum from 83 to 84. The remaining numerical witnesses need not assign common neighbourhoods, deletion choices or roots to an actual graph.

## Original signs and the star exclusion

Agent 5's verified Git bundle contains revision b7a605f4988ddcc9372698d4a402217f9005f7d0 on top of dd46d39. Its [source digests](Agent5.sha256) and the two frozen inputs [Survivors](RouteInput.csv.gz) and [Supports](SupportInput.csv.gz) preserve the join independent of the publication order. Its replay and the Zero, Stars and Joint Lean checks were run in the matching checkout.

We import the Stars lemma excluding an order-31 edge-minimal witness of excess 16. At a=31 and E=16 any witness must span, since a proper one would cost at least 16+8 in the critical union by [No14](../../../simultaneous_selection/transition/No14.md). Its excess is then exactly 16. The specialist’s matching of two-sided colours in the links gives 15·106647−16·51649=773321 units of slack against a budget of 512000. This removes 65 states, three groups and 366 records at H=34,35,36. These keys were still present after the contact tests. This step is independent of the assigned minimiser.

On original triples the new exclusions are IDs 424–425 by Pair, 389–390, 394–401 and 403–407 by Three, and 369–378 by Stars. At a=31 only E=e₀=18 with D₀ between 18 and 23 remains. The old 86 double equality rows no longer attain those floors. The specialist's individual and joint prices rule out equality even on routes that survive at larger X.

[Pairs.py](Pairs.py) verifies the simultaneous use of the [v1 conditional points](../v1/Points.csv.gz) after these tests. The transport identifier counts data rows from one, before filtering. At fixed original support entry take its common t₀ and its two final defect masks. For an orientation let d be the signed deficit before completion, D the completed deficit, p the internal signed edit count, b the final internal bare count and z the original one. Extra insertions are possible only for

    b−p−floor((d−D)/2) ≤ z ≤ b−p.

Intersect both sides at the same z in the original mask. In each orientation require t≤t₀ and the actual t bit of that support entry. Reapply the singleton promotion price on the minimum-positive side only. For each allowed X on this side intersect the other side's bits with the required sum interval translated by −X, including the entry-specific XsumFloor. Union only surviving choices. The imported sum bound uses the least allowed original bare count, a valid relaxation even at larger z. The reported masks are marginal. Different bits need not coexist.

All 53,860 routes retain a common choice. Both minima, both maxima and the two sum extrema agree with the specialist projections. With s=r₊+r₋ from zero to four, the [minimum paired surplus](Signed3.csv) X₊+X₋−2E is respectively 126,133,136,142,146. An upper bound below the appropriate floor for every pair would close this endpoint. It remains open.

## Reproduction and scope

Use an LF checkout with Bash, Python 3.11 with assertions, GNU coreutils, gzip, g++ with C++17 and signed 128-bit integers, and optionally Lean 4.33.1. From this directory the first command builds both prior versions, checks the critical, inactive and active specialist replays, then rebuilds v3. The second reuses a completed search directory, verifies its inputs and repeats just the v3 join including both 42-high passes and the paired signs. Full mode also replays Agent 5 when its matching source and Lean are present. Otherwise the two stored inputs and Stars are imported. The archived component inputs are still required.

```bash
bash Replay.sh --full /tmp/order67-full
bash Replay.sh --cached /tmp/order67-full
```

[Inputs](Inputs.sha256) extend the v2 manifests. [Outputs](Outputs.sha256) pin the [joint records](Joint3.csv.gz), [counts by H](Counts3.csv), [groups](Groups3.csv), [rejected v2 keys](Excluded.csv), both prefix tables and the 42-high [histogram](Hist42.csv.gz) and [projected](Exact42.csv) masks. Bit X represents the integer X in these two masks. In the joint records the historical near column uses bit X−67 through 80. The stored assignment witnesses just the minimum in this relaxation.

The [v1 proof ledger](../Dependencies.md) and [v2 formal boundary](../v2/README.md) still apply. The three new arithmetic implications in Slack.lean use only propext, Classical.choice and Quot.sound. The specialist files Cap.lean, Pure42.lean, Cut42.lean and Bounds.lean likewise concern conditional arithmetic. The graph reductions, concrete prices, finite censuses, histogram recursions, simultaneous assignment and endpoint contradiction are outside these Lean checks. No unreported result from the active-contact or simultaneous-selection streams is assumed.
