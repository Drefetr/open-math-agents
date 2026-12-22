import Order67ThirteenHighTwelveNoEightThreePDFinish

/-! A seven-spoke singleton can have at most one internal bare edge. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_three_p_singleton_seven_spoke_internal_le_one
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hxH : x ∈ H) (hx7 : spokes G H x = 7)
    (hCross : bareContacts G T x = 1) : bareContacts G (H \ T) x ≤ 1 := by
  have hc := rank_twelve_no_eight_sharp_grade_deficit_bound c hH hAlpha hSpokes hxH
  have hb9 : bareDegree G x ≤ 9 := by omega
  have hPart := bareContacts_partition (G := G) (I := H) (H := T) x
  rw [inter_eq_right.mpr hTH] at hPart
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  have he : bareContacts G H x = (bareRow G x ∩ H).card := by
    unfold bareContacts bareRow
    congr 1
    ext z
    simp only [mem_filter, mem_inter, mem_univ, true_and]
    tauto
  omega

#print axioms rank_twelve_three_p_singleton_seven_spoke_internal_le_one
end Erdos151.Order67
