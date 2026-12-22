# Active contacts at 42 highs, round three

**Result.** With the historical graph inputs, at 42 highs in the reduced noncolourable host, the induced excess satisfies **e≤22**. At B=0 or 1, **e≤20**. Here B counts internal bare edges. The surviving projection has **129 states in four groups and 271 records**. In every remaining record **X−E≥63**. The proposed upper bound X≤E+61 is still open. The method excludes every surplus at the three removed excesses and gives upper bounds on the others.

The cap e≤22 also holds for any support of 25 vertices with internal marked minimum degree eight, ambient K₄-freeness, no safe fourteen and a good exterior colouring under the coverage hypotheses. In particular a minimal 25-vertex witness has at most 111 edges in the project interval. All its vertices are lows, leaving fewer than 25 lows outside, so the [order transfer](../../critical_transfer/RoundTwo.md) gives the exterior colouring. At 111 edges the witness uses every induced marked edge. Apply this separately to each witness. A larger union need not obey the 25-vertex bound.

## What changes in the catalogue

The base is 35a58112dc83945441280707cd9e1dd2ca34ee56 with the [Hall replay](../../hall/ReplayFrontier.py). The counts are groups (H,a,E), states (H,a,E,D) and records (H,a,E,D,e,j).

| Stage | All groups | States | Records | H=42 groups | States | Records |
|---|---:|---:|---:|---:|---:|---:|
| Hall induced caps | 390 | 6,551 | 39,502 | 7 | 220 | 727 |
| Also e≤22 at a=25 | 372 | 6,271 | 37,522 | 4 | 162 | 400 |
| Also all support and price tests here | 372 | 6,238 | 37,393 | 4 | 129 | 271 |

The 111-edge ceiling overlaps Agent 1's concurrent result and includes Agent 3's 112-edge ceiling. The additional reduction here beyond the 111-edge ceiling is **33 states and 129 records**, all at H=42. Do not add the overlapping reductions. A separate intersection with Agent 6's v1 Joint.csv.gz (SHA-256 `4c1924dc66d47be71d038db0714a478c2cdfdfcade0cf9ee07667ae0354d5078`) gives 388/6,460/38,190 → 370/6,167/36,269. This is a filter on that snapshot. A joint re-enumeration can give different extrema.

| H=42 critical excess E | Records left | Projected min X | Projected max X | Target upper |
|---:|---:|---:|---:|---:|
| 16 | 131 | 79 | 139 | 77 |
| 18 | 86 | 81 | 139 | 79 |
| 20 | 44 | 83 | 137 | 81 |
| 22 | 10 | 85 | 135 | 83 |

At E=22 necessarily e=22. There are 17 surviving (D,B,u,c,n) choices across the ten records. The possible D are 22,23,24,27,28,29,31,32,33,34. For B=2 only D=22,23 survive and all highs are pure. For the entire e=22 stratum including smaller E, B=2,3,4 account for 8,48,12 support rows respectively. The earlier equality X−E=62 and every strict-surplus record at E≥24 are gone. There is no implication about the value of X before signing. The 119-origin join has 187 successor states and 135,929 paired rows on this baseline. All use a>25, so these filters leave that join unchanged.

## Mathematical argument and dependencies

* **Imported.** [JointProof](../../integration/JointProof.md), [Terminal](../../integration/Terminal.md), [TwoEnds](../../integration/TwoEnds.md), [Partners](../Partners.md) and [Hall streams](../../hall/Order67HallStreams.md) establish the reduction, projection and input floor. Use [Coverage](../../inactive_recurrence/Coverage.md), [Prices](../../inactive_recurrence/closure43/Prices.md), [Caps](../../pure_neighbourhoods/five/Caps.md), [Nineteen](../../pure_neighbourhoods/five/Nineteen.md) and the cited Ramsey and root estimates. Historical graph searches remain assumptions.
* **New derivation.** [Weighted](Weighted.md) combines [six-label restoration](SixRestore.md), the [two-bare cap-seven test](TwoBare.md), [seven-label restoration](RestoreSeven.md), the [eight-label test](Eight.md), a modified integer coverage price and a recursion through triangle-free exterior subgraphs. This proof of the common 111-edge ceiling uses no concurrent agent output. It gives lower bounds 104,102,98 on the total contact count clipped per exterior vertex at four for B=0,1,2 respectively.
* **Upper bounds.** [Upper](Upper.md) proves the mixed-count filter, 21-vertex test, repeated-contact rates and 1,568 integer histogram certificates. Its [integer example](Example.csv) has X=99 at E=18 and proves that the displayed upper relaxation alone cannot give the target. Its local rows cannot share active positions consistently.
* **Open.** The surviving rows are necessary conditions. The missing step is to force incompatible sharing across the remaining neighbourhoods, or otherwise lower the upper bounds below the actual record floors. The first small case is E=e=22, B=2 with 98 or 99 contacts. No proof of exclusion of 42 highs or of an original-33 successor is claimed.

## Integration interface

[Frontier.csv](Frontier.csv) contains all 3,922 Hall-baseline keys with a=25. Other keys are unchanged. At H<42 this file applies only the uniform e cap, so use the stronger per-B bounds when re-enumerating. [Supports.csv](Supports.csv) contains all 22,528 refinements of the 727 H=42 records obtained by joining [cuts.csv](../../inactive_recurrence/closure43/cuts.csv) and expanding each mixed-count mask. Of these 3,986 survive. Here B corresponds to aa in Latest, c to m in cuts, and n to the mixed count. K=125−e−2B−u. The columns Xmin and Xmax are imported record envelopes. cutMin is the imported minimum over the mask at fixed B,u. rate is the zero-based index in Prices.RATES. scalar and hist are checked upper bounds. The latter uses 168 as the trivial bound and −1 for an empty projection. The test field identifies the last stage, including price for survivors. Intersect lower and upper on the same row, then take the outer envelope across surviving rows. Keep a key if any refinement survives. The displayed minimiser in Latest is never used to eliminate other supports.

When integrating inside the search use the actual B,u,c,n. At a=25 impose the cap and clipped cut inequalities of Weighted. Only at H=42 use the additional upper and mixed-count tests. Use the actual X, or intersect with a valid interval on this same support. The masks and prices can rule out a support without asserting that the other retained statistics are jointly realisable.

## Replay

From order67_unified_interval run

```bash
python3 hall/ReplayFrontier.py
bash active_contacts/round3/Replay.sh --imports
```

Use Bash, Python 3.10+, g++ with C++17 and assertions enabled. The driver includes the Hall replay. The optional --imports repeats Caps, EightThree and RestoreOne. Omitting that flag trusts these published inputs. To print an additional independent filter pass, append the path of a compatible joint CSV gzip, preferably absolute. No comparison run overwrites either baseline. The driver builds in a temporary directory and reproduces Prices.csv, Supports.csv and Frontier.csv byte for byte. The SHA-256 checks in Check.py pin Latest and cuts. The checked input digests for the origin and transport tables appear in the Hall replay output. No optimiser participates in verification. [Bounds.lean](Bounds.lean) covers only arithmetic implications from the stated hypotheses. It was not compiled in the authoring environment.
