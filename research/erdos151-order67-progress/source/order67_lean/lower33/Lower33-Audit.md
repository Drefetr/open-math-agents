# Erdős 151 · Original lower bound of 33 highs

20 December 2026 · [Integration snapshot](https://github.com/Drefetr/open-math-agents/tree/02424758be60e12bb98985a76fb1b838c0d8c092). Paths below are relative to that snapshot. This is a dependency audit and a checked conditional reduction. The original lower bound is still open in Lean.

## The exact interface

The first argument of `Threshold.combine` in `order67_lean/integration/Integration06.lean` is

```lean
∀ G : Host, K4Free G → Cap G → ¬ Reduction.Colourable (marked G) →
  33 ≤ highCount G
```

Here Cap rules out a safe fourteen-set. The statement concerns the original host. Prove impossibility through 32. The case of exactly 33 on a reduced host comes later. The lower argument needs neither the value of the Ramsey function at 67 nor a proof of the colourable branch at 30–32. It does use numerical triangle-free comparison bounds and good colourings on restrictions.

The general reduction can increase the number of highs. A lower bound on its output cannot be pulled back by monotonicity. In fixed-count arguments use a separate maximal extension adding only edges between two current highs without a common neighbour. Prove termination, preservation of K₄-freeness, Cap, the high set, marked relation and witnesses, and the resulting common-neighbour condition for nonadjacent highs. Reuse the spare-edge lemmas. Keep the labels inherited when restricting.

There is one productive use of the full reduction here. `Exterior41.original_floor30` in `order67_lean/integration/Room30.lean` transports **individual witness order** back by labelled witness equivalence. Lean 12–15 together must supply all four fields of Inputs on completed, unsigned hosts with at least 30 highs. Check the actual combined signatures when they land. This would give order at least 27 for every witness here at 30–32. A theorem requiring 33 highs as input cannot establish this entry condition.

## Remaining proof obligations

| Original highs | Lean work required | Acceptance test |
|---|---|---|
| ≤25 | Import `Order67G11TwentyFive.lean` and use `safe_fourteen_of_at_most_twenty_five_high`. Transport clique-freeness, high count and safety through Lean 05 to contradict Cap. | Compile the endpoint and consumer with the pinned toolchain and inspect axioms. The historical narrow build was incomplete. The separate broad build failure does not certify failure of this endpoint. |
| 26–29 | Use `Order67G11LowerFrontier.md` and `order67_lower/`. Connect actual degrees, high contacts, active/inactive vertices, pure roots, links, heavy populations, repair and reversal, crossings and losses to the weighted deletion and price rows. | For each count derive False from a real host. The 14 historical Lower modules include local arithmetic and dual bounds. Audit their imports and hypotheses before reuse. LiveDeletion uses at most 41 lows. |
| 30 | Follow `order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/Order67Lower30.md`. Establish strict density, contact matching, deletion recurrence, comparison floors and the full price yielding even e ≤ 98. | Apply the five ranges 14–20, 22–28, 30, 32–46, 48–102 with their exact hypotheses. A stronger lower floor can restrict their domains. |
| 31 | Same source. Prove even e ≤ 100 and the ten prices for e ≥ 18, splitting e = 18 at T ≤ 28 versus T ≥ 29. | With the conditional cut below these suffice. Otherwise recover the eight e = 14,16 refinements and the subsequent historical exclusions in Order67Lower32. |
| 32 | Use `order67_lower33/{Upper32,Boundary,BipWidth,Order67Lower33}.md`. Derive e+m < 104, exclude even e ≥ 22, and prove spanning for e ≤ 20. Derive P ≥ 1 and m ≤ D−e ≤ 7. | Supply the 89 chord colourings on seven link types, width comparisons, inactive and crossing bounds, simultaneous selections, insertion savings and seven-spoke ordering argument. Connect them to every retained case with its parity, slack or plain hypotheses. |
| Assembly | Export the displayed statement, reusing the same original host and reducing to the fixed-count extension only inside the cases. | Apply it as the first argument of combine, check imports and print axioms. Report any remaining assumptions separately. |

### Two shared dependencies that can dominate the work

1. **Triangle-free comparison floors.** Trace the exact floor entries used by retained rows through `order67_lower/{Order67LowerFloors,Order67LowerCatalogue,Order67LowerOverlap}.md`. The research replay uses published numerical inputs and class counts for 2,657 graphs at (31,73) and 6,592 at (32,81). Valid, pairwise distinct representatives prove only the lower direction on class counts. Prove exhaustiveness in Lean, find a checked imported result, or replace the affected floors and recertify the prices. Keep these assumptions visible until discharged. The local link catalogue for Lean 14–15 is separate.
2. **Graph-to-certificate coverage.** A negative weighted sum is useful once the host produces legal columns, all equalities and inequalities in the correct direction, and valid multiplicity and rounding bounds. Use `Order67G11LowerDual.lean` and Lean 04 where applicable. Establish coverage of the applicable deletion recurrence, including terminal and nonempty transitions. The historical table has 194,348 data rows. A digest or a price replay alone does not prove this coverage.

## Checked shortcut for 30–32

Let A be the union of witness supports, T its size and J the full marked graph induced on A. Write e = 2|E(J)| − 8T. For a single witness Q let N be its order and F = 2|E(Q)| − 8N. The existing critical graph is the union of witness edges and need not equal J.

* **Proved in Lower33.lean.** J has support A, and F ≤ e. At a vertex of Q use degree monotonicity. At an omitted active vertex, another witness supplies degree at least eight in J.
* **Still required.** Prove the density input T < 2e. The historical TenPrice route gets 760N ≤ 1524F by triangle rank and local prices, then excludes equality N = 2F and transfers to A by the critical cut. For this application an order-27 floor rules out equality orders 24 and 28. Check 32 and 36 where needed. Prove the critical cut and the local link and incidence arguments. Ensure any density needed for smaller deletion states is justified separately.
* **Still required.** Formalise the implication in `order67_unified_interval/simultaneous_selection/round5/PathRank.md`. For 26 ≤ N ≤ 31 and F ≤ 18 it gives 64N ≤ 102F. This requires the prescribed-path, seed and rank arguments. The general 65-edge prescription result alone does not supply it.
* **Proved conditionally.** If e < 18 then parity gives e ≤ 16, so 27 ≤ N ≤ T ≤ 31. Thus 1,728 ≤ 64N ≤ 102F ≤ 1,632. This eliminates the last two excesses at 31 and the first two at 32.
* **Spanning still required.** At 32, a witness omitting an active vertex intersects a witness through that vertex since both have order ≥ 27 and T ≤ 35. A cut of at least eight gives e ≥ F+8. The individual density bound implies F ≥ 14, impossible when e ≤ 20. This also makes any one active deletion colourable.
* **Proved conditionally.** At e = 18 with spanning, T = 29, 30, 31 would imply 1,856 ≤ 64T ≤ 1,836. The range of PathRank ends at 31. At e = 20 there is no analogous reduction here.

### Precisely which prices remain

The inventory counts historical noncolourable replay entries in three logs, excluding separate intermediate replays and all costs of proving the new inputs. Counts are a candidate workload, not a minimality or runtime claim.

| Source | Retained entries | Columns |
|---|---:|---:|
| 26 | 6 | 226,738 |
| 27 | 6 | 219,884 |
| 28 | 5 | 191,841 |
| 29 | 13 | 541,635 |
| 30 | 6 | 275,183 |
| 31 | 11 | 464,158 |
| 32 upper | 8 | 338,574 |
| 32 boundary | 7 | 281,051 |
| 32 final | 15 | 505,556 |
| **Total** | **77** | **3,044,620** |

Reproduction uses `order67_lower/verification/complete.log` excluding colour files, `Replay.txt` beside Order67Lower30.md selecting H30 and H31 except H31e14 and H31e16, and `order67_lower33/Replay.txt` keeping the first 15 prices and final indices below. Before the shortcut these three groups contain 120 noncolourable checks over 4,675,957 columns. Retain shared intermediate lemmas even when dropping a historical end verdict.

In `order67_lower33/Cases.json`, let D = Σ over A of (5−b) and P count active vertices of bare degree five. Enumerate D from e to e+7 and P from max(1,T−D) to T−ceil(D/5), inclusive.

| e | T | Tuples (e,T,D,P) | One-based cases |
|---|---|---:|---|
| 18 | 27, 28, 32–35 | 858 | 33–35, 39–46 |
| 20 | 27–35 | 1,394 | 47–50 |

Case 33 covers the remaining T = 28 part of 36. All retained entries have level −1. I checked the 15 numeric ranges against Cases.json and independently enumerated the 2,252 tuples. Lean proves coverage even without using the upper deficit bound. The graph hypotheses and numerical validity of the certificates remain separate obligations.

## Recommended next decisions

Start the floor dependency audit and the common host-to-row construction first. Test PathRank on its hardest local lemma before choosing it over the historical small-excess proof. In parallel, a narrow endpoint check through 25 would settle how much of the historical import chain needs repair. Keep the broad compilation paused. The 26–29 route does not require extending the exterior selection below 30.

## Verification scope

Lower33.lean imports the pinned Room30 module. With the repository modules on LEAN_PATH run `lean -DwarningAsError=true Lower33.lean`. Lean 4.33.1 accepted the file. The printed dependencies of exc_le, atLeast18, skipMiddle and cover are confined to propext, Classical.choice and Quot.sound. This audit used the published logs for column counts. It did not regenerate every certificate, run the historical broad build or modify the shared branch.
