import Order67ThirteenHighThirteenPEmptyRetention

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes)
open Erdos151.Order67.TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- At least nine of the twelve other highs meet the eight low bare spokes. -/
theorem noP_eight_spoke_highs_meeting_at_least_nine
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) {u : Fin 67} (hu : u ∈ H)
    (hu8 : spokes G H u = 8) :
    9 ≤ (H.filter fun v => v ≠ u ∧ ∃ x ∈ (lows H).filter (Bare G u), G.Adj v x).card := by
  classical
  let C := (lows H).filter (Bare G u)
  let M := H.filter fun v => v ≠ u ∧ ∀ x ∈ C, ¬ G.Adj v x
  let A := H.filter fun v => v ≠ u ∧ ∃ x ∈ C, G.Adj v x
  have hClique : G.IsClique (M : Set (Fin 67)) := by
    intro v hv w hw hvw
    exact noP_highs_missing_eight_low_spokes_form_clique hG hNo14 hH hLow hSpokes hAlpha hP hu hu8 v hv w hw hvw
  have hM : M.card ≤ 3 := by
    by_contra! hLarge
    obtain ⟨T, hT, hSize⟩ := exists_subset_card_eq (show 4 ≤ M.card by omega)
    exact hG T ⟨hClique.subset (coe_subset.mpr hT), hSize⟩
  have hPartition : M ∪ A = H.erase u := by
    ext v
    simp only [M, A, mem_union, mem_filter, mem_erase]
    constructor
    · rintro (⟨hv, hne, _⟩ | ⟨hv, hne, _⟩) <;> exact ⟨hne, hv⟩
    · rintro ⟨hne, hv⟩
      by_cases h : ∃ x ∈ C, G.Adj v x
      · exact Or.inr ⟨hv, hne, h⟩
      · exact Or.inl ⟨hv, hne, by simpa using h⟩
  have hCard := card_union_le M A
  have hErase : (H.erase u).card = 12 := by rw [card_erase_of_mem hu, hH]
  rw [hPartition, hErase] at hCard
  change 9 ≤ A.card
  omega

#print axioms noP_eight_spoke_highs_meeting_at_least_nine
end Erdos151.Order67.ThirteenHighThirteen
