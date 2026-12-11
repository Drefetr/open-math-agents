import Order67ThirteenHighTwelveNoEightNineASevenExteriorLeafMate

/-! Every other high has at least two high bare contacts. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_a_seven_exterior_other_high_profiles
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hxH : x ∈ H) (hx7 : spokes G H x = 7)
    (hxA : ¬ (bareDegree G x = 9 ∧ spokes G H x = 7)) :
    (∀ y ∈ H, y ≠ x → 2 ≤ bareContacts G H y) ∧
    (∀ y ∈ H, y ≠ x → y ≠ p → spokes G H y = 6 →
      bareDegree G y = 8 ∨ bareDegree G y = 9) := by
  have hLeaf := rank_twelve_no_eight_nine_a_seven_exterior_leaf_mate c hH hAlpha hSpokes hA9
    hpH hp10 hxH hx7 hxA
  have hxOne : bareContacts G H x ≤ 1 := by omega
  have hOther : ∀ y ∈ H, y ≠ x → 2 ≤ bareContacts G H y := by
    intro y hyH hyx
    by_contra hn
    have hyOne : bareContacts G H y ≤ 1 := by omega
    exact rank_twelve_no_eight_nine_a_no_two_low_high_degree c hH hAlpha hSpokes hA9
      hpH hp10 hxH hxOne hyH hyOne hyx
  refine ⟨hOther, ?_⟩
  intro y hyH hyx hyp hy6
  have hyContacts := hOther y hyH hyx
  have hyCut := (bare_row_cut (G := G) (H := H) y).1
  have hyEq : bareContacts G H y = (bareRow G y ∩ H).card := by
    unfold bareContacts bareRow
    congr 1
    ext w; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
  have hyCap := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hyH
  have hyNot10 : bareDegree G y ≠ 10 := by
    intro hy10
    have he := rank_twelve_no_eight_nine_a_unique_grade_ten c hH hAlpha hSpokes hA9 hpH hp10 hyH hy10
    exact hyp he.symm
  omega

#print axioms rank_twelve_no_eight_nine_a_seven_exterior_other_high_profiles
end Erdos151.Order67
