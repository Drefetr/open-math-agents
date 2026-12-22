# Lean 21 · Comparison floors on the original 67 labels

**The original lower bound is still open.** The published prices depend on the two Ramsey catalogues. Removing them breaks 55 of the 77 retained checks, including H28_e8 and H30e14. New integer prices bypass both catalogues through H31, subject to graph hypotheses. At H32 the replacement covers the full-excess bound and even internal excesses from 26 through 102, plus part of the lower range. **At H32, 359 arithmetic triples remain** under the indicated assumptions. Nothing here establishes that a new census is necessary.

The initial decision is [Decision.md](Decision.md), published separately at 0e3495e9c30333bc8aa0c54a99b0d3883894ef20. Research started at 2746c6e9dcff5eba1873382b86a20ce4f1bf4e73, four commits after Lower33 at 6be97b7fe59748a78929ef85a2ca8cd6c7f404a1. The intervening directories were floor125, histogram27 and r13survival. In particular the later Init-only histogram27/Ramsey.lean supplies the closed-neighbourhood identity and small order limits. The historical comparison and price sources were unchanged.

Here T is the size of the active union and D is the sum of 5 minus bare degree on that union. These are domains for subsequent work. They need not be realisable.

| Internal excess e | T | Uncovered D | Triples |
|---:|---|---|---:|
| 18 | 27–28 or 32–35 | 18–33 | 96 |
| 20 | 27–35 | 20–32 | 117 |
| 22 | 27–35 | 22–31 | 90 |
| 24 | 29–35 | 24–31 | 56 |

[Residual32.csv](Residual32.csv) subtracts the domains of the replacement vectors after Lower33.skipMiddle. [Ranges.lean](Ranges.lean) proves the complementary inequalities in `split32`. Its theorem `remaining32` takes exclusion on the priced domains as an explicit hypothesis. See [Focus32Low.md](Focus32Low.md) and [Focus32Mid.md](Focus32Mid.md).

## What the new files establish

| Part | Evidence | Outstanding proof |
|---|---|---|
| Scalar and charged recurrence on arbitrary subsets, unconditional 324 at order 67 | [Recurrence.lean](Recurrence.lean), Lifts, Charges, Erase, Small, Core | None for these theorems |
| Historical 338, alternative 335, weighted comparisons and selection | [Tables.lean](Tables.lean), Weak, Boost, [Terminal.lean](Terminal.lean), [Bridge.lean](Bridge.lean) | Explicit finite lists of graph propositions below |
| New survivor estimates after deletion | [Survivors.lean](Survivors.lean) | Original individual order, rank, density, and the current size ceiling |
| Representatives, overlapping deletions and narrower completeness targets | [Catalogue.md](Catalogue.md) and Catalogue.py | Upper class counts or the stated restricted coverage, graph proof and certified finite replay |
| Catalogue-free improvements at cap eleven and twelve | [Structure.md](Structure.md), Catalogue.md and Structure.py | Mathematical proofs with checked arithmetic, outside Lean |
| All historical price tests and weakened variants | [Early.md](Early.md), [Later.md](Later.md) | Graph coverage, formal deletion induction and certified price computation |
| Alternative prices through H31 and part of H32 | Early.md, Later.md, [Focus31.md](Focus31.md), Focus32Mid.md, Focus32Low.md | Same formal obligations, the extra structural arguments in those files and the remaining H32 cases |

No theorem here assumes 33 highs, imports the conjecture, or uses a higher interval exclusion. The price files are **numerical certificates conditional on the respective graph models**. Discovery can use floating point. Verification reads only integer coefficients, recomputes all charged columns and includes each multiplicity allowance. The Lean checker does not import Python, C++ or any optimiser verdict.

## Graph interface

Import `order67_lean.comparisonfloors.Survivors`. All declarations below are in `Erdos151.Order67.ComparisonFloors`. Open `Reduction`, `Exterior41`, `Lower33` and `Weighted27.Ramsey` under `Erdos151.Order67`. [Consumer.lean](Consumer.lean) exercises the types.

```lean
Floor (s n b : Nat) : Prop :=
  ∀ F : Host, TF F → ∀ P : Set67, Bound F P s → count P = n → 2 * (b : Int) ≤ mass F P P

restricted {s n b : Nat} (fl : Floor s n b) {F : Host} {P : Set67}
    (tf : ∀ i, P i → ∀ j, P j → ∀ k, P k → ¬ Tri F i j k)
    (cap : Bound F P s) (size : count P = n) : 2 * (b : Int) ≤ twice (cut F P)

step {s top n b a c : Nat} {prev : List Nat}
    (lim : Limit s top) (old : Valid s prev) (pass : test s top prev n b a c = true) :
    Floor (s+1) n b

iterate {s top : Nat} {prev row : List Nat} {items lines : List (Nat × Nat)}
    (lim : Limit s top) (old : Valid s prev) (given : Seeds (s+1) items)
    (ok : check s top prev items row lines = true) : Valid (s+1) row

elementary67 : Floor 13 67 324
via39 (p : Floor 10 39 113) : Floor 12 55 216 ∧ Floor 12 56 227 ∧ Floor 13 67 325
viaTwelve (p : Floor 12 56 227) (q : Floor 12 57 240) (r : Floor 12 58 251) :
    Floor 13 67 326
validStrong12 (h : Nine) (g : Ten) : Valid 12 strong12
validStrong13 (h : Nine) (g : Ten) : Valid 13 strong13
validWeak12 (h : Nine) (g : Elementary) : Valid 12 weak12
validBoost12 (h : Nine) (g : Elementary) (z : Improvements) : Valid 12 boost12
```

Here TF means triangle-free. Bound quantifies over every independent subset of P. The vertices remain Fin 67. A floor counts unordered edges, mass and twice count both orientations, and `mass_edges` relates the two. No ambient degree cap is needed for these results. Valid means all natural indices satisfy the stated bounds, with zero for missing entries. Limit rules out larger orders by selecting a smaller subset. No transition can discard a high child index without this order proof.

For target cap s+1, write d for current degree, n for order and m for unordered edges. Closed-neighbourhood deletion leaves n−1−d vertices and m−D edges, where D is the sum of neighbouring degrees. Thus a line c+ad below d²+Tₛ(n−1−d) at every admissible d gives (n−2a)m ≥ nc by summing. Test uses strict inequality at b−1, with 2a<n. The kernel checks the order exclusions, exceptional seeds, degrees and rounding. `eraseStep` uses ordinary vertex deletion. `liftTwo` eliminates a tight degree-two root by testing low degrees again in a smaller graph. `liftDeficit` bounds the total degree shortfall below k and charges the root and neighbours against the same budget. It gives T₈(26) ≥ 52, T₈(29) ≥ 72 and T₁₂(52) ≥ 182 unconditionally. The same lemma with k=7 proves `at51` on the stronger cap-eleven row.

### Explicit mathematical inputs

Each entry in the following table is a **separate proposition** `Floor s n b`, named by the structure and field n followed by the order. No number is postulated as an axiom.

| Structure | Cap | Orders | Bounds in order | Source to discharge |
|---|---:|---|---|---|
| Nine | 9 | 29–35 | 58, 66, 72, 79, 90, 99, 107 | Weakenings of Table 5 |
| Ten | 10 | 37–39 | 101, 110, 119 | Order67LowerCatalogue and Order67LowerOverlap, or any direct proof |
| Elementary | 9 | 31, 32 | 73, 81 | Table 5 |
| Elementary | 11 | 47 | 168 | Order67LowerFloors |
| Elementary | 12 | 51, 58 | 178, 261 | Order67LowerFloors |
| Improvements | 11 | 48, 49 | 180, 192 | Catalogue.md and Structure.md |

Nine.n36 and Nine.n37 are **proved** at 114 and 119 by deletion. The stronger route uses just Nine and Ten. In particular the historical T₁₂(51) and T₁₂(58) improvements and the order-42 exclusion are unnecessary *given Ten directly*. The weaker Nine values alone do not justify the historical proof of Ten. For weak and boost, the two lower Nine fields at 31 and 32 follow from Elementary by `weaken`. The shared Elementary argument includes n58 for weak even though boost derives 261 from its new child row.

| Row | Orders | Kernel-checked with Nine and Ten |
|---|---|---|
| T₁₀ | 37–39 | 101, 110, 119 |
| T₁₁ | 44–49 | 139, 149, 159, 170, 180, 191 |
| T₁₂ | 51–58 | 178, 190, 201, 213, 225, 237, 250, 261 |
| T₁₃ | 55–67 | 185, 195, 208, 219, 231, 243, 256, 270, 282, 296, 310, 324, 338 |

The Lean T₁₂ bounds for 41–45 are 88, 96, 103, 110, 119. The historical array has 91, 97, 104, 112, 120. All T₁₂ entries at 46–66 and all T₁₃ entries at 55–67 match their respective replays. The twelve terminal lines in each of the three regimes pass **with the weaker low entries**. The direct high-root, pure-root and selection applications are above this range. No assertion of full table equality is needed.

## Consumers

```lean
live (h : Nine) (g : Ten) {j : Nat} (lo : 1 ≤ j) (hi : j ≤ 12)
    (cap : Cap G) (ok : ComparisonOK G P F) (size : count P = 67-j) :
    (val strongPay (j-1) : Int) + bill F P theta ≤ 58 * mass F P P

selection (h : Nine) (g : Ten) (cap : Cap G) (ok : ComparisonOK G P F)
    (size : count P = 66) :
    37224 + bill F P theta + 6*(count (fun x => P x ∧ into F P x = 13) : Int) ≤
      116 * edges (cut F P)

allHigh {n b : Nat} (fl : Floor 12 n b) (cap : Cap G) (ok : ComparisonOK G P F)
    {x : V} (outside : ∀ y, P y → y ≠ x ∧ ¬ G.adj x y) (size : count P = n) :
    4 * (b : Int) ≤ 4 * edges (cut F P)

liveGate (k : K4Free G) (floor27 : WitnessCore.OrderFloor G 27)
    (rank : RankBound G) (density : WitnessDensity G)
    (bad : ¬ Colourable (inherited G P)) (small : count (survivors G P) ≤ 36) :
    27 ≤ count (survivors G P) ∧ 18 ≤ exc (state G P) ∧
      (count (survivors G P) : Int) < 2 * exc (state G P)
```

* **Lean 24** can use `live`, `liveWeak` or `liveBoost` with the actual comparison after j deletions. The index is j−1. At j=1 the three payments are 37,224, 36,943 and 36,960. Use `smallThree` for the supplementary 26–27 estimates. Any substitution of bare degrees for comparison degrees requires the inclusion of retained bare edges and monotonicity of the fee.
* **Lean 25** can take `ok := comparison_ok good` from `good : Good (inherited G P) c`. The set P lies outside the closed neighbourhood of x, possibly with additional deletions. The independent set extends safely by x, giving cap twelve in `anchored`. For example `high53` proves 804 ≤ 4 times the edge count at n=53. The price still needs the width accounting and the valid number of further deletions.
* **Lean 26** can use `selection` for **any** choice satisfying ComparisonOK. `ordinary66` instantiates it for the inherited good colouring. The alternative `selectionBoost` uses 36,960 and fee 6,18,32,46 on degrees 10–13, retaining the six-unit degree-thirteen bonus. The comparison hypothesis, simultaneous choices and insertion savings remain to be proved for the intended selected graph.

For `liveGate`, survivors are the union of supports of original witnesses still supported on P. State is the full inherited marked graph induced there. Every survivor witness contributes at most the state excess. If its excess equals the state excess, it spans the union. Otherwise a second intersecting witness would have an edge crossing its support, since `connected` rules out a split of an edge-minimal witness. This gives a strict degree increase at an old vertex. `span_eq` formalises the argument. The stronger eight-edge cut used elsewhere remains separate.

Here `WitnessDensity G` is strict density N < 2F of each original witness. RankBound is the path-rank input for orders 26–31 and F ≤ 18. The required original order floor at 30 or more highs can come from `Exterior41.original_floor30`, conditional on privateGroups, failure, survival and prices on the qualifying completed unsigned hosts. These four fields are not supplied here. We never infer the original high count from a later completed host or reapply Cap to a deletion state. Initial T, J and e use the full union, its induced marks and twice its edge count minus 8T. Q, N and F refer to an individual minimal witness. Full excess E adds the marked crossing count m to e.

## Dependency audit

The historical scripts cite [Goedgebeur and Radziszowski](https://arxiv.org/pdf/1210.5826). The paper uses index s+1 for cap s. Separate the following inputs.

1. Theorem 2 gives the elementary envelope max(0,n−s,3n−5s,5n−10s,6n−13s). The scripts initialise each scalar calculation with this bound.
2. Table 5 supplies the cap-nine row at 29–41, respectively 58, 66, 73, 81, 90, 99, 107, 117, 128, 139, 151, 161, 172, and no cap-nine graph at 42. Table 9 is recomputed and checked. The general published envelope and the order-42 exclusion are both absent from the new Lean proof with explicit Nine and Ten inputs.
3. Table 15 supplies the missing upper direction on class counts at (31,73) and (32,81). Both lists were checked for validity and pairwise inequivalence. Replaying all 32,055,602 overlap matches reproduces the four historical conclusions **on those lists**. For the regular 117 case only maximum degree six is needed. For the other cases the listed maximum degrees are observations. [Catalogue.md](Catalogue.md) gives sufficient coverage on root pairs, including the exceptional 38 case and a nine-root criterion at 117 edges. Those weaker statements have not been proved for unknown parents. The replay took 196.18 s and measures list checking only. No fresh generation run was started.

The published arithmetic is in order67_lower/Order67LowerFloors.py, Order67LowerCatalogue.py and Order67LowerOverlap.py with the accompanying C++ and Markdown. The early consumers are LiveDeletion.cpp and Order67Small29.py in that directory. Later consumers include Floor.cpp and Verify.py under order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30, then Upper32.py, Boundary.py and Check33.py in order67_lower33. The matching files in the bundled prior are checked against the root copies. Early.md and Later.md give the precise row and coefficient changes.

* [Transitions.csv](Transitions.csv) traces scalar parents, graph seeds, order exclusions, slope witnesses and degree queries for the base, 000, 112 and improved 31 replays and the Lean rows. Its source and consumer columns identify the two ends of a dependency. For scalar children the last column is the minimum for that fixed line, clipped below by zero. For a terminal line it is the analogous minimum with the displayed b. A blank bound on an order-limit row means that the order is excluded. Kernel means proved here, conditional means a Lean derivation with the listed input structures, replay means external integer arithmetic, and open or external identifies a required proposition for that route. A scalar query is still logged if a stronger explicit floor wins.
* [EarlyInputs.csv](EarlyInputs.csv) and [LaterInputs.csv](LaterInputs.csv) map prices to cap, order, bound and source. They distinguish possible uses from self-checks, coarse terminal domains and zero-priced rows. The additional files ending in Inputs.csv map the new price families. For the lower H32 selection method the terminal j=1 degree arguments also supply the pointwise test. Fields recording an invocation do not establish essentiality.
* [Impact.csv](Impact.csv) joins 12 complete propagations with the 77 retained and 125 total checks. There are 30 early checks, 47 retained later, 43 additional historical and five intermediate or alternative checks. [Early.csv](Early.csv) and [Later.csv](Later.csv) give the signed pre-correction value, allowance and corrected numerator on 4,872,028 columns per variant (3,044,620 retained). Variant 112 matches every corresponding published price log. Variant 000 fails 102 of 125. H28_e8 first fails at +72,108,529,767. H30e14 first fails in the later series at +593,226,737,828. A surviving later price still needs its predecessor hypotheses.
* [LaterVariants.csv](LaterVariants.csv) records the degree differences, paired charges, terminal slopes, rounded losses and deletion hashes. In all eleven weaker variants the order-66 pointwise test fails. Its minimum falls from 564 to 558 in 000. The unrelated cap-eleven improvements raise it to 560. Two balanced local profiles in Later.md show why optimising just the slope cannot restore 37,224. [Sensitivity.csv](Sensitivity.csv) lowers one cap-nine child by one while holding the other children and Ten fixed and allowing T₁₂(51) ≥ 178 for free. Every change lowers part of the requested scalar slice. Some do not break any fixed terminal line. This is a local sensitivity test, not a proof of logical independence.

### Existing formal results

Historical files inspected include Order67Generalisation11ElementaryTriangleFloors.lean (318), Order67G11TriangleLiftCoverage.lean (324), Order67G11TriangleSevenCoverage.lean (325) and Order67G11TriangleTwelveCoverage.lean (`twelve67`, 326). The last two use the historical SimpleGraph/Feasible interface. The cap-twelve rows there supply at least 227, 240 and 251 at 56–58. The restricted-set adapters needed by `viaTwelve` have not been built. Alternatively `via39` propagates the elementary 113 premise proved on paper at the end of Structure.md. The stronger conditional bounds in Order67G11PairLower.lean need extra degree sums. Order67G11LowerTerminal.lean checks arithmetic with local sums provided. ResidualRamseyInputs.lean has conditional inputs. None supplies the required complete comparison family.

The source search also covered FormalConjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and mathlib at 0df444a360eaa60ab8c11dca51a86af692955474, including the graph libraries, Ramsey material and problem 151. I found no applicable checked Table 5, Table 15 or Ten theorem there. This was a source audit. The large historical Mathlib chain was left paused.

## Reproduction

From the repository root with the pinned Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6), Python 3.10+ and g++ supporting C++17, run the following. Keep assertions enabled. Use a private TMPDIR with adequate space.

```bash
F=order67_lean/comparisonfloors
sha256sum --quiet -c "$F/Pins.sha256"
python3 -B "$F/Extract.py"
python3 -B "$F/check.py"
python3 -B "$F/Catalogue.py" --overlap
for name in Structure Early Later EarlyReplacement Later30 Focus31 Focus31Tail Focus32Tail Focus32Mid Focus32Low
do
  python3 -B "$F/$name.py" || exit 1
done
```

Extract.py checks the generated Lean data and CSVs byte for byte. Its `--write` option regenerates Small, Core, Tables, Weak, Boost, Transitions, Impact, Sensitivity and Residual32. The other generators and independent input hashes are documented beside their proofs. Pins.sha256 covers the focused Lean dependencies, local code, numerical files and selected research sources. check.py builds only the import closure, serially in a temporary directory with warnings as errors, then verifies the exact axiom reports. Consumer.lean checks that the same line accepts 338 and rejects 339, rejects a missing deletion row and rejects the strong selection line on weak12.

The clean serial build took 71.185 s for 50 modules and 32 axiom reports. Every report used only propext, Classical.choice and Quot.sound. The starting revision was reconciled through f6067ce705ebbd70dca16e3b54eebef606a04b05. The new pathrank directory offers a conditional route to RankBound and still has local coverage obligations.

| Replay or generation with checks enabled | Wall seconds |
|---|---:|
| Catalogue.py --overlap | 196.18 |
| Structure.py | 0.31 |
| Early.py --write | 498.95 |
| Later.py | 246.84 |
| EarlyReplacement.py | 19.35 |
| Later30.py | 15.51 |
| Focus31.py | 21.10 |
| Focus31Tail.py | 16.04 |
| Focus32Tail.py | 10.07 |
| Focus32Mid.py | 13.73 |
| Focus32Low.py | 15.33 |

The next numerical target is the e = 24 slice at T = 29–35 and D = 24–31. A repair must also handle the smaller excesses. The next formal consumers can use the conditional graph inequalities now, without committing to either a complete Ramsey enumeration or its elimination.
