import Order67ThirteenHighTwelveNoPSixSevenSpokeGradeCapRound4

/-! Two high bare neighbors saturate a seven-spoke high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_six_seven_spoke_two_neighbors_exact_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {z p q : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hzH : z ∈ H) (hz7 : spokes G H z = 7) (hpH : p ∈ H) (hqH : q ∈ H)
    (hpq : p ≠ q) (hzp : Bare G z p) (hzq : Bare G z q) :
    H.filter (Bare G z) = {p,q} := by
  have hSub : ({p,q} : Finset (Fin 67)) ⊆ H.filter (Bare G z) := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_filter.mpr ⟨hpH,hzp⟩
    · exact mem_filter.mpr ⟨hqH,hzq⟩
  have hCap := rank_twelve_no_p_six_seven_spoke_grade_cap_round4 ctx hH hAlpha hP h6 z hzH hz7
  obtain ⟨hCut,hRow⟩ := ManyHigh.bare_row_cut (G := G) (H := H) z
  rw [hRow] at hCut
  have hContacts : bareContacts G H z ≤ 2 := by omega
  apply (eq_of_subset_of_card_le hSub ?_).symm
  have hPair : ({p,q} : Finset (Fin 67)).card = 2 := by simp [hpq]
  change bareContacts G H z ≤ _
  omega

#print axioms rank_twelve_no_p_six_seven_spoke_two_neighbors_exact_round4
end Erdos151.Order67
