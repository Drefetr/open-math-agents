import Order67ThirteenHighTwelveNoEightMarkedFourOmittedSharp

/-! The marked four-high exterior has no large internal degree. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_marked_four_no_large_internal
    {G : SimpleGraph (Fin 67)} {H T I : Finset (Fin 67)} {u a x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hT4 : T.card = 4) (haT : a ∈ T)
    (huT : u ∈ T) (huI : u ∉ I)
    (hCross : ∀ z ∈ H \ T, bareContacts G T z = 2)
    (haTwo : bareContacts G (H \ T) a = 2)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hSelected : I ∩ T ⊆ ({a} : Finset (Fin 67)))
    (hxU : x ∈ H \ T) : bareContacts G (H \ T) x ≤ 2 := by
  by_contra! hxMany
  let U := H \ T
  let O := U \ I
  let N := U.filter (Bare G x)
  let A := U.filter (Bare G a)
  let S := I ∩ H
  have haFew : bareContacts G U a ≤ 2 := by
    change bareContacts G U a = 2 at haTwo
    omega
  have hSym : ∀ z w, Bare G z w → Bare G w z := by
    intro z w h
    exact ⟨ h.1.symm, fun ⟨ t, hwt, hzt ⟩ => h.2 ⟨ t, hzt, hwt ⟩ ⟩
  have hxA := rank_twelve_marked_four_large_internal_sees_anchor hT4 haT hCross haFew hxU hxMany
  have hxI : x ∉ I := rank_twelve_marked_four_no_selected_large_internal
    c hH hAlpha hSpokes hTH hT4 haT huT huI hCross haFew hI hI12 hSelected hxU hxMany
  have hCost : ∀ z ∈ I ∩ U, bareContacts G U z ≤ 7 - spokes G H z := by
    intro z hz
    have hzI := (mem_inter.mp hz).1
    have hzU := (mem_inter.mp hz).2
    have hzSmall : bareContacts G U z ≤ 2 := by
      by_contra! hzMany
      exact (rank_twelve_marked_four_no_selected_large_internal c hH hAlpha hSpokes
        hTH hT4 haT huT huI hCross haFew hI hI12 hSelected hzU hzMany) hzI
    exact (rank_twelve_marked_four_small_internal_cost c hH hAlpha hSpokes hTH
      (mem_sdiff.mp hzU).1 (hCross z hzU) hzSmall).2
  have hO := rank_twelve_marked_four_maximum_omitted_sharp c hH hAlpha hSpokes
    hTH huT huI haFew hI hI12 hSelected hCost
  change O.card ≤ if a ∈ I then 2 else 1 at hO
  have hxO : x ∈ O := mem_sdiff.mpr ⟨ hxU, hxI ⟩
  have hNselected : N ⊆ I := by
    intro y hyN
    have hyU := (mem_filter.mp hyN).1
    have hxy := (mem_filter.mp hyN).2
    by_contra hyI
    have hyO : y ∈ O := mem_sdiff.mpr ⟨ hyU, hyI ⟩
    by_cases haI : a ∈ I
    . have hAsub : A ⊆ O := by
        intro z hzA
        have hzU := (mem_filter.mp hzA).1
        have haz := (mem_filter.mp hzA).2
        have hzI : z ∉ I := by
          intro hzI
          exact (hI haI hzI haz.1.ne) haz.1
        exact mem_sdiff.mpr ⟨ hzU, hzI ⟩
      have hA2 : A.card = 2 := haTwo
      have hO2 : O.card ≤ 2 := by simpa [haI] using hO
      have hEq : A = O := eq_of_subset_of_card_le hAsub (by omega)
      have hya : Bare G a y := (mem_filter.mp (hEq.symm ▸ hyO)).2
      exact hxy.2 ⟨ a, hxA.1.symm, hya.1 ⟩
    . have hO1 : O.card ≤ 1 := by simpa [haI] using hO
      have hxSub : ({x} : Finset (Fin 67)) ⊆ O := singleton_subset_iff.mpr hxO
      have hEq : ({x} : Finset (Fin 67)) = O := eq_of_subset_of_card_le hxSub (by simp; omega)
      have hymem : y ∈ ({x} : Finset (Fin 67)) := hEq.symm ▸ hyO
      have hyx : y = x := by simpa using hymem
      exact hxy.1.ne hyx.symm
  have hNsub : N ⊆ S := by
    intro y hy
    exact mem_inter.mpr ⟨ hNselected hy, (mem_sdiff.mp (mem_filter.mp hy).1).1 ⟩
  have hDelta := rank_twelve_maximum_selected_deficit_le_two c hH hAlpha hSpokes hI hI12
  change (∑ z ∈ S, (7 - spokes G H z)) ≤ 2 at hDelta
  have hNsum := sum_le_sum_of_subset_of_nonneg (s := N) (t := S)
    (f := fun z => 7 - spokes G H z) hNsub (by intros; omega)
  have hEach : ∀ y ∈ N, 1 ≤ 7 - spokes G H y := by
    intro y hy
    have hyU := (mem_filter.mp hy).1
    have hxy := (mem_filter.mp hy).2
    have hyI := hNselected hy
    have hxCont : 1 ≤ bareContacts G U y := by
      have hMem : x ∈ U.filter (Bare G y) := mem_filter.mpr ⟨ hxU, hSym x y hxy ⟩
      exact card_pos.mpr ⟨ x, hMem ⟩
    have hc := hCost y (mem_inter.mpr ⟨ hyI, hyU ⟩)
    omega
  have hNlower := sum_le_sum hEach
  simp only [sum_const, smul_eq_mul, mul_one] at hNlower
  change 3 ≤ N.card at hxMany
  omega

#print axioms rank_twelve_marked_four_no_large_internal
end Erdos151.Order67
