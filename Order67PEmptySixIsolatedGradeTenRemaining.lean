import Order67PEmptySixIsolatedHoldersFinish
import Order67PEmptySixIsolatedStarFinish

/-! The only remaining grade-ten shape with six ordinary-isolated hubs. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_isolated_forces_grade_ten_five_spokes
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hIso : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, ¬ G.Adj x y) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ v ∈ H, bareDegree G v = 10 ∧ spokes G H v = 5 ∧
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ v ∉ J ∧ J.card = 13 ∧
        J \ bareRow G v = U ∧ bareContacts G (J \ H) v = 2 ∧
        (∑ x ∈ J ∩ H, (7 - spokes G H x)) = 0 := by
  intro U
  have hLarge : ∃ v, 10 ≤ bareDegree G v := by
    by_contra! h
    exact noP_six_isolated_grade_nine_impossible hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hIso (fun x => by have := h x; omega)
  obtain ⟨v,hvLarge⟩ := hLarge
  have hvH : v ∈ H := by
    by_contra hn
    have := hLow v hn
    omega
  have hv10 : bareDegree G v = 10 :=
    Nat.le_antisymm (noP_six_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount hvH) hvLarge
  have hv4 : spokes G H v ≠ 4 := fun h =>
    noP_six_isolated_no_grade_ten_four_spokes hG hNo14 hH hLow hSpokes hAlpha hCount hIso hvH hv10 h
  obtain ⟨J,hJ,_,hvJ,hAdd,hCases⟩ :=
    noP_six_isolated_grade_ten_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hvH hv10
  rcases hCases with ⟨_,hc,_⟩ | ⟨hn,hc,hk,hBudget⟩
  · exact False.elim (hv4 hc)
  have hA : (bareRow G v).card = 10 := (TwelveHighUpper.bare_row_card v).trans hv10
  have hPart := card_sdiff_add_card_inter J (bareRow G v)
  rw [hAdd,hk,hn] at hPart
  have hRemain := card_sdiff_add_card_inter (bareRow G v) J
  rw [inter_comm (bareRow G v) J,hA] at hRemain
  have hLowCut := (ManyHigh.bare_row_cut (G := G) (H := H) v).1
  have hRowLow : (bareRow G v \ H).card = spokes G H v := by
    have hh := card_sdiff_add_card_inter (bareRow G v) H
    omega
  have hL := card_sdiff_add_card_inter (bareRow G v \ H) J
  have hLoss := card_le_card (sdiff_subset_sdiff_left J
    (sdiff_subset : bareRow G v \ H ⊆ bareRow G v))
  have hEq : (bareRow G v \ H) ∩ J = (J \ H).filter (Bare G v) := by
    ext x
    simp only [bareRow,mem_inter,mem_sdiff,mem_filter,mem_univ,true_and]
    tauto
  rw [hRowLow,hEq] at hL
  change ((bareRow G v \ H) \ J).card + bareContacts G (J \ H) v = spokes G H v at hL
  have hv8 : spokes G H v ≠ 8 := by omega
  have hvX : v ∈ H \ U := mem_sdiff.mpr ⟨hvH,fun he => hv8 (mem_filter.mp he).2⟩
  have hSub : bareRow G v ∩ H ⊆ (H \ U).erase v := by
    intro x hx
    obtain ⟨hxA,hxH⟩ := mem_inter.mp hx
    have hvx := (mem_filter.mp hxA).2
    refine mem_erase.mpr ⟨hvx.1.ne.symm,mem_sdiff.mpr ⟨hxH,?_⟩⟩
    intro hxU
    exact hIso x hxH (mem_filter.mp hxU).2 v hvH hvx.1.symm
  have hHigh := card_le_card hSub
  have hX7 : (H \ U).card = 7 := by
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),hH,show U.card = 6 from hCount]
  rw [card_erase_of_mem hvX,hX7] at hHigh
  have hc5 : spokes G H v = 5 := by omega
  have hSame : J ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by
    rw [show U.card = 6 from hCount,show (J ∩ U).card = 6 from hk])
  exact ⟨v,hvH,hv10,hc5,J,hJ,hvJ,hn,hAdd.trans hSame,by omega,by omega⟩

#print axioms noP_six_isolated_forces_grade_ten_five_spokes
end Erdos151.Order67.ThirteenHighThirteen
