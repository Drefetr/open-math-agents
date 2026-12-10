import Order67PEmptySixIsolatedTwoCenterTerminal
import Order67PEmptySixIsolatedTenPurity

/-! The five-spoke terminal forces a near initial pair to consist of pure vertices. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
theorem noP_six_isolated_two_center_near_initial
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hIso : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, ¬ G.Adj x y)
    (hv : v ∈ H) (hv10 : bareDegree G v = 10) (hv5 : spokes G H v = 5)
    (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hI : G.IsIndepSet I) (hn : 9 ≤ I.card)
    (ht : (I ∩ H).card + 16 ≤ 2 * I.card)
    (hr : 16 ≤ I.card + bareContacts G (I \ H) u) :
    (I ∩ H).card + 16 = 2 * I.card ∧
      ∀ x ∈ I ∩ H, ∀ y, G.Adj x y → Bare G x y := by
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hI
  obtain ⟨hSize,hLost,_⟩ := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  let A := (I \ H).filter (Bare G u)
  have hAsub : A ⊆ I := (filter_subset _ _).trans sdiff_subset
  have hKeep : 16 ≤ J.card + bareContacts G (J \ H) u := by
    have hALost := (card_le_card (sdiff_subset_sdiff_left J hAsub)).trans hLost
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxA,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxIL,hux⟩ := mem_filter.mp hxA
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxIL).2⟩,hux⟩
    have hLe : (A ∩ J).card ≤ bareContacts G (J \ H) u := card_le_card hSub
    have hAcard : A.card = bareContacts G (I \ H) u := rfl
    omega
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  obtain ⟨hj11,hj6,w,hw,hwv,hw10,hw4,hOther⟩ :=
    noP_six_isolated_two_center_near_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso
      hv hv10 hv5 hu hu8 huJ hJ hLocal (by omega) (by omega) hKeep
  have hRet (x : Fin 67) (hx : x ∈ I ∩ H) : x ∈ J ∩ H := by
    refine mem_inter.mpr ⟨?_,(mem_inter.mp hx).2⟩
    by_contra hxJ
    have hp : 0 < ((I ∩ H) \ J).card := card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,hxJ⟩⟩
    omega
  refine ⟨by omega,?_⟩
  intro x hx y hxy
  have hxJ := hRet x hx
  by_cases hxv : x = v
  · subst x
    exact noP_six_isolated_grade_ten_pure hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso
      hv hv10 (by omega) hxy
  by_cases hxw : x = w
  · subst x
    exact noP_six_isolated_grade_ten_pure hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso
      (mem_inter.mp hw).2 hw10 hw4 hxy
  have hxH := (mem_inter.mp hx).2
  have hx8 := hOther x hxJ hxv hxw
  have hyH : y ∉ H := fun hy => hIso x hxH hx8 y hy hxy
  exact noP_eight_spoke_low_purity hG hNo14 hH hLow hSpokes hAlpha hP x hxH hx8 y hyH hxy

#print axioms noP_six_isolated_two_center_near_initial
end Erdos151.Order67.ThirteenHighThirteen