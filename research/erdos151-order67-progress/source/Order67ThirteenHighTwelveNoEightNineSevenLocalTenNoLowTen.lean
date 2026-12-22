import Order67ThirteenHighTwelveNoEightNineSevenLocalTenThreeTens

/-! Degree-ten anchors in the remaining local ten all have five spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_seven_local_ten_no_low_ten
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (huH : u ∈ H) (hu10 : bareDegree G u = 10) (hu4 : spokes G H u ≤ 4)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card = 4) (huI : u ∈ I)
    (hKeep : (bareRow G v ∩ H) ⊆ I)
    (hRet : 6 ≤ bareContacts G (I \ H) v) (hTotal : 8 ≤ bareContacts G I v) : False := by
  have hBud := rank_twelve_no_eight_nine_seven_ten_low_spoke_ten_budget c hH hAlpha hSpokes
    hvH huH hu10 hu4 hI hLocal hI10 hWidth huI hRet hTotal
  have hProfile := rank_twelve_no_eight_nine_seven_ten_low_spoke_ten_profile c hH hAlpha hSpokes
    hvH huH hu10 hu4 hI hLocal hI10 hWidth huI hRet hTotal
  have hCut := (bare_row_cut (G := G) (H := H) v).1
  have hCenter : bareContacts G (I ∩ H) v = 2 := by
    have he : (I ∩ H).filter (Bare G v) = bareRow G v ∩ H := by
      ext x
      simp only [mem_filter, mem_inter, bareRow, mem_univ, true_and]
      constructor
      . intro hx
        exact ⟨ hx.2, hx.1.2 ⟩
      . intro hx
        exact ⟨ ⟨ hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx.1⟩, hx.2⟩), hx.2 ⟩, hx.1 ⟩
    unfold bareContacts
    rw [he]
    omega
  let T := I ∩ H
  have hTH : T ⊆ H := inter_subset_right
  have hTind : G.IsIndepSet T := by
    intro x hx y hy hxy
    exact hI (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxy
  have huT : u ∈ T := mem_inter.mpr ⟨ huI, huH ⟩
  have hCrossT : ∀ y ∈ H \ T, bareContacts G T y = 2 := by
    intro y hy
    have hyH := (mem_sdiff.mp hy).1
    have hyT := (mem_sdiff.mp hy).2
    have hyI : y ∉ I := fun hyI => hyT (mem_inter.mpr ⟨ hyI, hyH ⟩)
    by_cases he : y = v
    . subst y; exact hCenter
    . exact rank_twelve_no_eight_nine_seven_ten_low_spoke_ten_omitted_contacts c hH hAlpha hSpokes
        hvH huH hu10 hu4 hI hLocal hI10 hWidth huI hRet hTotal hyH hyI he
  exact rank_twelve_no_eight_marked_four_impossible c hH hAlpha hSpokes
    hTH hTind hWidth huT hu10 hProfile.1 hBud.2.1 hProfile.2.1 hProfile.2.2 hCrossT

#print axioms rank_twelve_no_eight_nine_seven_local_ten_no_low_ten
end Erdos151.Order67
