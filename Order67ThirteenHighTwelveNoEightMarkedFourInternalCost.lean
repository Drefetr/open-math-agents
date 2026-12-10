import Order67ThirteenHighTwelveNoEightMarkedFourNoSelectedLarge

/-! Internal contacts cost selected low-spoke deficit. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_marked_four_small_internal_cost
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hxH : x ∈ H)
    (hCross : bareContacts G T x = 2)
    (hSmall : bareContacts G (H \ T) x ≤ 2) :
    bareDegree G x ≤ 9 ∧ bareContacts G (H \ T) x ≤ 7 - spokes G H x := by
  have hPart := bareContacts_partition (G := G) (I := H) (H := T) x
  rw [inter_eq_right.mpr hTH] at hPart
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  have hHigh : bareContacts G H x = (bareRow G x ∩ H).card := by
    unfold bareContacts bareRow
    congr 1
    ext z
    simp only [mem_filter, mem_inter, mem_univ, true_and]
    tauto
  have hb := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hxH
  have hs := hSpokes x hxH
  have hb9 : bareDegree G x ≤ 9 := by
    by_contra! h
    have he : bareDegree G x = 10 := by omega
    have hc := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hxH he
    omega
  exact ⟨ hb9, by omega ⟩

#print axioms rank_twelve_marked_four_small_internal_cost
end Erdos151.Order67
