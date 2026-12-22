import Order67ThirteenHighTenExteriorHighCrossingTerra

/-! Grade-nine and grade-ten selected highs force ordinary row crossings. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem eight_exterior_selected_grade_crossings {G : SimpleGraph (Fin 67)}
    {H P K J : Finset (Fin 67)} {z w : Fin 67}
    (ctx : ManyHigh.Context G H) (h13 : H.card=13) (ha : G.indepNum=10)
    (hP : P ⊆ H) (hA : H \ P = insert w K) (hKJ : K ⊆ J) (hKH : K ⊆ H)
    (hInd : G.IsIndepSet (↑J : Set (Fin 67))) (hz : z ∈ K) :
    (if bareDegree G z=10 then 5 else if bareDegree G z=9 then 2 else 0) ≤
      bareContacts G P z + (if Bare G z w then 1 else 0) ∧
    (if bareDegree G z=10 then 4 else if bareDegree G z=9 then 1 else 0) ≤
      bareContacts G P z := by
  have hcross := eight_exterior_selected_high_crossing hP hA hKJ hInd hz
  have hsp := seven_spokes ctx h13 ha z (hKH hz)
  have hCut := (ManyHigh.bare_row_cut (G:=G) (H:=H) z).1
  rw [(ManyHigh.bare_row_cut (G:=G) (H:=H) z).2] at hCut
  change bareContacts G H z + spokes G H z = bareDegree G z at hCut
  have hTen : bareDegree G z=10 → 5≤bareContacts G H z :=
    fun h => grade_ten_needs_five_high_bare_contacts ctx ha h
  by_cases h10 : bareDegree G z=10
  · have hh := hTen h10
    simp only [if_pos h10]
    by_cases hw : Bare G z w <;> simp [hw] at hcross ⊢ <;> omega
  · by_cases h9 : bareDegree G z=9
    · simp only [if_neg h10,if_pos h9]
      by_cases hw : Bare G z w <;> simp [hw] at hcross ⊢ <;> omega
    · simp only [if_neg h10,if_neg h9,zero_le, true_and]

#print axioms eight_exterior_selected_grade_crossings
end Erdos151.Order67.RankTenJoint
