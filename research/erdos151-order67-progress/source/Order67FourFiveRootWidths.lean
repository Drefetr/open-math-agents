import Order67FourFiveWidthCheck
import Order67NineAnchorLargeDensity
import Order67ResidualDensityTwelveFourRootProjection

/-! Width bounds for a root cut in a graph with no four-clique or
independent five-set. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem four_five_independent_cut_width {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) {R P S : Finset (Fin n)}
    (hR : ∀ J ⊆ R, G.IsIndepSet J → J.card ≤ 4)
    (hPR : P ⊆ R) (hSR : S ⊆ R) (hPS : Disjoint P S) (hInd : G.IsIndepSet P)
    (hLow : 2 ≤ P.card) (hHigh : P.card ≤ 4) :
    S.card - fourFiveCommonMissCap P.card ≤ ∑ i ∈ P, (S.filter (G.Adj i)).card := by
  let M := S.filter fun y => ∀ i ∈ P, ¬ G.Adj i y
  have hMiss (J : Finset (Fin n)) (hJ : J ⊆ M) (hJInd : G.IsIndepSet J) :
      P.card + J.card ≤ 4 := by
    have hJS : J ⊆ S := hJ.trans (filter_subset _ _)
    have hDis : Disjoint P J := hPS.mono_right hJS
    have hUnion : G.IsIndepSet (P ∪ J : Finset (Fin n)) := by
      intro x hx y hy hne hAdj
      rcases mem_union.mp hx with hxP | hxJ <;> rcases mem_union.mp hy with hyP | hyJ
      · exact hInd hxP hyP hne hAdj
      · exact (mem_filter.mp (hJ hyJ)).2 x hxP hAdj
      · exact (mem_filter.mp (hJ hxJ)).2 y hyP hAdj.symm
      · exact hJInd hxJ hyJ hne hAdj
    simpa only [card_union_of_disjoint hDis] using hR _ (union_subset hPR (hJS.trans hSR)) hUnion
  have hCap : M.card ≤ fourFiveCommonMissCap P.card := by
    interval_cases hp : P.card <;> simp only [fourFiveCommonMissCap]
    · exact card_le_eight_of_independent_two hG (fun J hJ hJInd => by have h := hMiss J hJ hJInd; omega)
    · exact card_le_three_of_independent_one hG (fun J hJ hJInd => by have h := hMiss J hJ hJInd; omega)
    · by_contra! hNonempty
      obtain ⟨x, hx⟩ := card_pos.mp hNonempty
      have h := hMiss {x} (singleton_subset_iff.mpr hx) (by simp)
      rw [card_singleton] at h
      omega
  have hCover : S \ M ⊆ P.biUnion (fun i => S.filter (G.Adj i)) := by
    intro y hy
    obtain ⟨hyS, hyM⟩ := mem_sdiff.mp hy
    have hTouch : ∃ i ∈ P, G.Adj i y := by
      by_contra! hNo
      exact hyM (mem_filter.mpr ⟨hyS, hNo⟩)
    obtain ⟨i, hi, hAdj⟩ := hTouch
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hyS, hAdj⟩⟩
  have hPaid := (card_le_card hCover).trans card_biUnion_le
  have hSplit := card_sdiff_add_card_eq_card (filter_subset (fun y => ∀ i ∈ P, ¬ G.Adj i y) S)
  change (S \ M).card + M.card = S.card at hSplit
  change S.card - fourFiveCommonMissCap P.card ≤ ∑ i ∈ P, (S.filter (G.Adj i)).card
  omega

open Classical in
theorem four_five_independent_root_width {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (v : Fin n) {P : Finset (Fin n)}
    (hP : P ⊆ G.neighborFinset v) (hInd : G.IsIndepSet P)
    (hLow : 2 ≤ P.card) (hHigh : P.card ≤ 4) :
    let S := Gᶜ.neighborFinset v
    S.card - fourFiveCommonMissCap P.card ≤ ∑ i ∈ P, (S.filter (G.Adj i)).card := by
  have hDis : Disjoint P (Gᶜ.neighborFinset v) := Finset.disjoint_left.mpr fun x hx hxS =>
    ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset _ _).mp hxS)).2
      ((G.mem_neighborFinset _ _).mp (hP hx))
  exact four_five_independent_cut_width hG (R := univ)
    (fun _ _ => four_five_independent_card_le_four hGc) (subset_univ _) (subset_univ _) hDis hInd hLow hHigh

/-- The necessary width and weighted subset conditions supplied by an
actual minimum-degree root. -/
structure FourFiveRootWidthModel (s d budget : Nat) (neighbors : Array Nat) (w : Fin d → Nat) : Prop where
  rowLower : ∀ i, d - 1 - residualRootNeighborDegree d neighbors i.val ≤ w i
  rowUpper : ∀ i, w i ≤ 12 - residualRootNeighborDegree d neighbors i.val
  independenceBound : ∀ P : Finset (Fin d), (atlasGraphOfRows (n := d) neighbors).IsIndepSet P → P.card ≤ 4
  independent : ∀ P : Finset (Fin d), (atlasGraphOfRows (n := d) neighbors).IsIndepSet P →
    2 ≤ P.card → P.card ≤ 4 → s - fourFiveCommonMissCap P.card ≤ ∑ i ∈ P, w i
  total : ∑ i : Fin d, w i ≤ budget

open Classical in
theorem four_five_root_labeled_width_model {n s d budget : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (v : Fin n)
    (neighbors : Array Nat) (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n)
    (hS : univ.map eS = Gᶜ.neighborFinset v) (hN : univ.map eN = G.neighborFinset v)
    (hIn : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows neighbors).Adj i j)
    (hMin : ∀ x, d ≤ G.degree x)
    (hBudget : (∑ x ∈ G.neighborFinset v, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card) ≤ budget) :
    FourFiveRootWidthModel s d budget neighbors
      (fun i => (residualRootLabeledSelection G eS eN i.val).card) := by
  let w (i : Fin d) := (residualRootLabeledSelection G eS eN i.val).card
  have hRow (i : Fin d) : d - 1 - residualRootNeighborDegree d neighbors i.val ≤ w i ∧
      w i ≤ 12 - residualRootNeighborDegree d neighbors i.val := by
    have h := residual_root_labeled_degree_split v neighbors eS eN hS hN hIn i
    have hLower := hMin (eN i)
    have hUpper := four_five_degree_le_thirteen hG hGc (eN i)
    change G.degree (eN i) = 1 + residualRootNeighborDegree d neighbors i.val + w i at h
    exact ⟨by omega, by omega⟩
  have hMapped (P : Finset (Fin d)) (hInd : (atlasGraphOfRows (n := d) neighbors).IsIndepSet P) :
      G.IsIndepSet (P.map eN) := by
    intro x hx y hy hne hAdj
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    exact hInd hi hj (fun he => hne (congrArg eN he)) ((hIn i j).mp hAdj)
  refine ⟨fun i => (hRow i).1, fun i => (hRow i).2, ?_, ?_, ?_⟩
  · intro P hInd
    simpa only [card_map] using four_five_independent_card_le_four hGc (hMapped P hInd)
  · intro P hInd hLow hHigh
    have hInside : P.map eN ⊆ G.neighborFinset v := by
      rw [← hN]
      exact map_subset_map.mpr (subset_univ _)
    have h := four_five_independent_root_width hG hGc v hInside (hMapped P hInd)
      (by simpa using hLow) (by simpa using hHigh)
    dsimp only at h
    rw [card_map, sum_map, ← hS, card_map, card_univ, Fintype.card_fin] at h
    refine h.trans_eq (sum_congr rfl fun i _ => ?_)
    rw [hS, residual_labeled_filter_card eS _ hS]
    simp [residualRootLabeledSelection, i.isLt]
  · have h := residual_root_labeled_cross_sum v eS eN hS hN
    rw [residual_range_sum] at h
    exact h.trans_le hBudget

end Erdos151.Order67
