import Order67FourFiveTwentyOneExterior
import Order67RootedCutPhysical

/-! Conditional graph-to-CNF reduction for an order-21 equality graph. -/

namespace Erdos151.Order67

open Finset SimpleGraph Std.Sat

/-- A finite width catalogue covers every exact root-width model with a
higher-degree neighbor. -/
def TwentyOneNearProfilesCovered (profiles : List (Nat × List Nat)) : Prop :=
  ∀ i : Fin 38, ∀ w : Fin 6 → Nat,
    let near := atlasLevel6Rows[i.val]?.getD #[]
    FourFiveRootWidthModel 14 6 (fourFiveRootWidthBudget 6 41 73 near) near w →
    (∑ j : Fin 6, w j) = fourFiveRootWidthBudget 6 41 73 near →
    (∃ j : Fin 6, 7 ≤ 1 + residualRootNeighborDegree 6 near j.val + w j) →
    (i.val, List.ofFn w) ∈ profiles

open Classical in
/-- Unsatisfiability of all supplied lower-column-bound formulas excludes an
order-21 equality graph, conditional on exact exterior and width coverage. -/
theorem four_five_twenty_one_no_eq_73_of_unsat_cuts
    {G : SimpleGraph (Fin 21)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card = 73)
    (graphs : List (Array Nat)) (profiles : List (Nat × List Nat))
    (patterns : Array Nat → Array Nat → List (Bool × Finset (Fin 21)))
    (hAtlas : ∀ (B : SimpleGraph (Fin 14)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 4 → B.edgeFinset.card = 41 →
      ∃ C ∈ residualFourteenCatalogue graphs, Nonempty (B ≃g C))
    (hProfiles : TwentyOneNearProfilesCovered profiles)
    (hUnsat : ∀ far ∈ graphs, ∀ pair ∈ profiles,
      let near := atlasLevel6Rows[pair.1]?.getD #[]
      (zeroIndexed (rootedCutFormula (d := 6) (s := 14) near far pair.2 6
        (patterns near far))).Unsat) : False := by
  obtain ⟨x, y, hx, hxy, hy, hFar⟩ :=
    four_five_twenty_one_tight_root_has_exterior_41 hG hGc hEdges
  have hMin := sparse_twenty_one_min_degree_ge_six hG hGc (by omega)
  have hSide : (Gᶜ.neighborFinset x).card = 14 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hx]
  obtain ⟨i, eN, w, hN, hNearEdges, hDegrees, hNear, hModel⟩ :=
    four_five_root_width_labeled_atlas hG hGc x hx hMin hSide hFar.ge hEdges.le
      atlasLevel6Rows atlasEightCover6
  let near := atlasLevel6Rows[i.val]?.getD #[]
  obtain ⟨far, hFarMem, eS, hS, hFarRows⟩ :=
    twenty_one_tight_fourteen_exterior_labeling hG hGc x hSide hFar graphs hAtlas
  have hSel (j : Fin 6) : (residualRootLabeledSelection G eS eN j.val).card = w j := by
    have h := residual_root_labeled_degree_split x near eS eN hS hN hNear j
    have hd := hDegrees j
    change G.degree (eN j) = 1 + residualRootNeighborDegree 6 near j.val + w j at hd
    omega
  have hCross := residual_root_labeled_cross_sum x eS eN hS hN
  rw [residual_range_sum] at hCross
  have hCross' : (∑ j : Fin 6, w j) =
      ∑ u ∈ G.neighborFinset x, ((Gᶜ.neighborFinset x).filter (G.Adj u)).card := by
    convert hCross using 1
    apply sum_congr rfl
    intro j hj
    exact (hSel j).symm
  have hPart := residual_root_edge_partition G x
  dsimp only at hPart
  have hTotal : (∑ j : Fin 6, w j) = fourFiveRootWidthBudget 6 41 73 near := by
    unfold fourFiveRootWidthBudget
    rw [hEdges, hx, hNearEdges, hFar, ← hCross'] at hPart
    change 73 = 6 + (atlasGraphOfRows (n := 6) near).edgeFinset.card + 41 +
      ∑ j : Fin 6, w j at hPart
    omega
  have hHigh : ∃ j : Fin 6, 7 ≤ 1 + residualRootNeighborDegree 6 near j.val + w j := by
    have hyN : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
    rw [← hN] at hyN
    obtain ⟨j, _, hj⟩ := mem_map.mp hyN
    refine ⟨j, ?_⟩
    rw [← hDegrees j, hj]
    exact hy
  have hProfile : (i.val, List.ofFn w) ∈ profiles := hProfiles i w hModel hTotal hHigh
  have hWidths (j : Fin 6) : ((Gᶜ.neighborFinset x).filter (G.Adj (eN j))).card =
      (List.ofFn w)[j.val]?.getD 0 := by
    have hPhysical : ((Gᶜ.neighborFinset x).filter (G.Adj (eN j))).card = w j := by
      rw [residual_labeled_filter_card eS _ hS]
      simpa [residualRootLabeledSelection, j.isLt] using hSel j
    fin_cases j <;> simpa using hPhysical
  exact no_physical_rooted_cut_of_unsat hG hGc x hN hS hNear hFarRows hWidths
    (fun j => hMin (eS j)) (hUnsat far hFarMem (i.val, List.ofFn w) hProfile)

end Erdos151.Order67
