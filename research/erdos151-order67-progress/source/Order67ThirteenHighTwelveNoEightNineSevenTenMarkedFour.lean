import Order67ThirteenHighTwelveNoEightNineSevenTenCrossings

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_seven_ten_marked_four
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu10 : bareDegree G u = 10) (hu4 : spokes G H u ≤ 4)
    (hvH : v ∈ H) (huv : Bare G u v) (hv9 : bareDegree G v = 9)
    (hv7 : spokes G H v = 7) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ OrdinaryLocal G I ∧ I.card = 10 ∧
      (I ∩ H).card = 4 ∧ u ∈ I ∧ spokes G H u = 4 ∧
      ((I ∩ H).filter (fun x => bareDegree G x = 10)).card = 3 ∧
      (∀ x ∈ ((I ∩ H).filter (fun x => bareDegree G x = 10)).erase u, spokes G H x = 5) ∧
      (∀ x ∈ (I ∩ H).filter (fun x => bareDegree G x ≠ 10), bareDegree G x = 9 ∧ spokes G H x = 7) ∧
      (∀ y ∈ H \ I, bareContacts G (I ∩ H) y = 2) := by
  obtain ⟨ I, hI, hLocal, hI10, hWidth, huI, hKeep, hRet, hTotal ⟩ :=
    rank_twelve_no_eight_nine_seven_ten_low_spoke_retained_ten c hH hAlpha hSpokes huH hu10 hu4 hvH huv hv9 hv7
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
  refine ⟨ I, hI, hLocal, hI10, hWidth, huI, hProfile.1, hBud.2.1, hProfile.2.1, hProfile.2.2, ?_ ⟩
  intro y hy
  by_cases he : y = v
  . subst y; exact hCenter
  . exact rank_twelve_no_eight_nine_seven_ten_low_spoke_ten_omitted_contacts c hH hAlpha hSpokes
      hvH huH hu10 hu4 hI hLocal hI10 hWidth huI hRet hTotal (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2 he

#print axioms rank_twelve_no_eight_nine_seven_ten_marked_four
end Erdos151.Order67
