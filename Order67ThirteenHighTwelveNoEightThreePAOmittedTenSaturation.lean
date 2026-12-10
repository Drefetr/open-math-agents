import Order67ThirteenHighTwelveNoEightThreePAOmittedNoBare

/-! Exact saturation forced by an omitted exterior grade ten. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_three_p_a_omitted_ten_saturation
    {G : SimpleGraph (Fin 67)} {H T I : Finset (Fin 67)} {a u w x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hT4 : T.card = 4) (haT : a ∈ T) (huT : u ∈ T) (huI : u ∉ I)
    (hwU : w ∈ H \ T) (hwCross : bareContacts G T w = 1)
    (hCross : ∀ z ∈ H \ T, z ≠ w → bareContacts G T z = 2)
    (haTwo : bareContacts G (H \ T) a = 2)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) (hSelected : I ∩ T ⊆ ({a} : Finset (Fin 67)))
    (hxU : x ∈ H \ T) (hx10 : bareDegree G x = 10) :
    x ≠ w ∧ w ∈ I ∧ Bare G x w ∧ bareContacts G (H \ T) x = 3 ∧
    spokes G H w = 7 ∧ (∑ z ∈ I ∩ H, (7 - spokes G H z)) = 2 ∧
    (∀ y ∈ ((H \ T).filter (Bare G x)).erase w, spokes G H y = 6) := by
  let U := H \ T
  let O := U \ I
  let N := U.filter (Bare G x)
  let M := N.erase w
  let S := I ∩ H
  have haFew : bareContacts G U a ≤ 2 := by change bareContacts G U a = 2 at haTwo; omega
  have hxI : x ∉ I := rank_twelve_three_p_a_no_selected_exterior_ten c hH hAlpha hSpokes
    hTH hT4 haT huT huI hwU hwCross hCross haFew hI hI12 hSelected hxU hx10
  have hO := rank_twelve_three_p_a_maximum_omitted_sharp c hH hAlpha hSpokes
    hTH hT4 haT huT huI hwU hwCross hCross haFew hI hI12 hSelected
  change O.card ≤ if a ∈ I then 2 else 1 at hO
  have hxO : x ∈ O := mem_sdiff.mpr ⟨ hxU, hxI ⟩
  have hNselected : N ⊆ I := by
    intro y hy
    have hyU := (mem_filter.mp hy).1
    have hxy := (mem_filter.mp hy).2
    by_contra hyI
    have hyO : y ∈ O := mem_sdiff.mpr ⟨ hyU, hyI ⟩
    exact (rank_twelve_three_p_a_omitted_exterior_no_bare_edge hI haTwo hO hxO hyO) hxy
  have hNsub : N ⊆ S := by
    intro y hy
    exact mem_inter.mpr ⟨ hNselected hy, (mem_sdiff.mp (mem_filter.mp hy).1).1 ⟩
  have hxH := (mem_sdiff.mp hxU).1
  have hxCap := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hxH hx10
  have hPart := bareContacts_partition (G := G) (I := H) (H := T) x
  rw [inter_eq_right.mpr hTH] at hPart
  change bareContacts G U x + bareContacts G T x = bareContacts G H x at hPart
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  have hHigh : bareContacts G H x = (bareRow G x ∩ H).card := by
    unfold bareContacts bareRow
    congr 1
    ext z
    simp only [mem_filter, mem_inter, mem_univ, true_and]
    tauto
  have hNbound : (if x = w then 4 else 3) ≤ N.card := by
    by_cases he : x = w
    . subst x
      simp only [if_true]
      change 4 ≤ bareContacts G U w
      omega
    . have hc := hCross x hxU he
      simp only [he, if_false]
      change 3 ≤ bareContacts G U x
      omega
  have hDelta := rank_twelve_maximum_selected_deficit_le_two c hH hAlpha hSpokes hI hI12
  change (∑ z ∈ S, (7 - spokes G H z)) ≤ 2 at hDelta
  have hMsub : M ⊆ S := (erase_subset w N).trans hNsub
  have hMsum := sum_le_sum_of_subset_of_nonneg (s := M) (t := S)
    (f := fun z => 7 - spokes G H z) hMsub (by intros; omega)
  have hSym : ∀ z t, Bare G z t → Bare G t z := by
    intro z t h
    exact ⟨ h.1.symm, fun ⟨ r, htr, hzr ⟩ => h.2 ⟨ r, hzr, htr ⟩ ⟩
  have hEach : ∀ y ∈ M, 1 ≤ 7 - spokes G H y := by
    intro y hy
    have hyNe := ne_of_mem_erase hy
    have hyN := mem_of_mem_erase hy
    have hyU := (mem_filter.mp hyN).1
    have hxy := (mem_filter.mp hyN).2
    have hyI := hNselected hyN
    have hyH := (mem_sdiff.mp hyU).1
    have hyCap := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hyH
    have hy9 : bareDegree G y ≤ 9 := by
      by_contra! hn
      have he : bareDegree G y = 10 := by omega
      exact (rank_twelve_three_p_a_no_selected_exterior_ten c hH hAlpha hSpokes
        hTH hT4 haT huT huI hwU hwCross hCross haFew hI hI12 hSelected hyU he) hyI
    have hxCont : 1 ≤ bareContacts G U y := by
      have hm : x ∈ U.filter (Bare G y) := mem_filter.mpr ⟨ hxU, hSym x y hxy ⟩
      exact card_pos.mpr ⟨ x, hm ⟩
    have hp := bareContacts_partition (G := G) (I := H) (H := T) y
    rw [inter_eq_right.mpr hTH] at hp
    change bareContacts G U y + bareContacts G T y = bareContacts G H y at hp
    have hc := hCross y hyU hyNe
    have hcy := (bare_row_cut (G := G) (H := H) y).1
    have he : bareContacts G H y = (bareRow G y ∩ H).card := by
      unfold bareContacts bareRow
      congr 1
      ext z
      simp only [mem_filter, mem_inter, mem_univ, true_and]
      tauto
    have hs := hSpokes y hyH
    omega
  have hMlower := sum_le_sum hEach
  simp only [sum_const, smul_eq_mul, mul_one] at hMlower
  have hM2 : M.card ≤ 2 := by omega
  have hxNe : x ≠ w := by
    intro he
    subst x
    have hwN : w ∉ N := by
      intro hwN
      exact (mem_filter.mp hwN).2.1.ne rfl
    have hEq : M = N := by simp [M, hwN]
    simp only [if_true] at hNbound
    rw [hEq] at hM2
    omega
  have hwN : w ∈ N := by
    by_contra hwN
    have he : M = N := by simp [M, hwN]
    rw [he] at hM2
    simp only [hxNe, if_false] at hNbound
    omega
  have hwI : w ∈ I := hNselected hwN
  have hwBare : Bare G x w := (mem_filter.mp hwN).2
  have hMcard : M.card = 2 := by
    change (N.erase w).card ≤ 2 at hM2
    rw [card_erase_of_mem hwN] at hM2
    change (N.erase w).card = 2
    rw [card_erase_of_mem hwN]
    simp only [hxNe, if_false] at hNbound
    omega
  have hN3 : N.card = 3 := by
    have hc := card_erase_of_mem hwN
    change M.card = N.card - 1 at hc
    omega
  have hDeltaEq : (∑ z ∈ S, (7 - spokes G H z)) = 2 := by omega
  have hMexact : (∑ z ∈ M, (7 - spokes G H z)) = ∑ _z ∈ M, (1 : Nat) := by
    simp only [sum_const, smul_eq_mul, mul_one, hMcard]
    omega
  have hMpoint := (sum_eq_sum_iff_of_le hEach).mp hMexact.symm
  have hwS : w ∈ S := mem_inter.mpr ⟨ hwI, (mem_sdiff.mp hwU).1 ⟩
  have hwM : w ∉ M := by simp [M]
  have hInsert : insert w M ⊆ S := insert_subset hwS hMsub
  have hInsertSum := sum_le_sum_of_subset_of_nonneg (s := insert w M) (t := S)
    (f := fun z => 7 - spokes G H z) hInsert (by intros; omega)
  rw [sum_insert hwM] at hInsertSum
  have hwCap := hSpokes w (mem_sdiff.mp hwU).1
  have hw7 : spokes G H w = 7 := by omega
  refine ⟨ hxNe, hwI, hwBare, ?_, hw7, hDeltaEq, ?_ ⟩
  . change N.card = 3; exact hN3
  . intro y hy
    have hp := hMpoint y hy
    omega

#print axioms rank_twelve_three_p_a_omitted_ten_saturation
end Erdos151.Order67
