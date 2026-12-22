import Order67ThirteenHighTwelveNoEightThreePAElevenThreeLinks

/-! The exceptional exterior ten is excluded by probing the singleton's P anchor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_three_p_a_exception_impossible
    {G : SimpleGraph (Fin 67)} {H T I : Finset (Fin 67)} {a u w x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hTind : G.IsIndepSet T) (hT4 : T.card = 4)
    (haT : a ∈ T) (huT : u ∈ T) (huI : u ∉ I) (hua : u ≠ a)
    (hTypes : ∀ z ∈ T, z ≠ a → bareDegree G z = 10 ∧ spokes G H z = 5)
    (hwU : w ∈ H \ T) (hwCross : bareContacts G T w = 1)
    (hCross : ∀ z ∈ H \ T, z ≠ w → bareContacts G T z = 2)
    (haTwo : bareContacts G (H \ T) a = 2)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) (hSelected : I ∩ T ⊆ ({a} : Finset (Fin 67)))
    (hxU : x ∈ H \ T) (hx10 : bareDegree G x = 10) : False := by
  let U := H \ T
  let N := U.filter (Bare G x)
  let M := N.erase w
  have haFew : bareContacts G U a ≤ 2 := by change bareContacts G U a = 2 at haTwo; omega
  have hSat := rank_twelve_three_p_a_omitted_ten_saturation c hH hAlpha hSpokes
    hTH hT4 haT huT huI hwU hwCross hCross haTwo hI hI12 hSelected hxU hx10
  have hxNe := hSat.1
  have hwBare := hSat.2.2.1
  have hN3 : N.card = 3 := hSat.2.2.2.1
  have hwN : w ∈ N := mem_filter.mpr ⟨ hwU, hwBare ⟩
  have hM2 : M.card = 2 := by
    change (N.erase w).card = 2
    rw [card_erase_of_mem hwN, hN3]
  have hxMissA := rank_twelve_three_p_a_omitted_ten_misses_anchor c hH hAlpha hSpokes
    hTH hT4 haT huT huI hua hwU hwCross hCross haTwo hI hI12 hSelected hxU hx10
  have hwMissA := rank_twelve_three_p_a_exception_singleton_misses_anchor c hH hAlpha hSpokes
    hTH hT4 haT huT huI hua hwU hwCross hCross haTwo hI hI12 hSelected hxU hx10
  have hSym : ∀ z t, Bare G z t → Bare G t z := by
    intro z t h
    exact ⟨ h.1.symm, fun ⟨ r, htr, hzr ⟩ => h.2 ⟨ r, hzr, htr ⟩ ⟩
  have hPN : (T.filter (Bare G w)).Nonempty := card_pos.mp (by change 0 < bareContacts G T w; omega)
  obtain ⟨ p, hp ⟩ := hPN
  have hpT := (mem_filter.mp hp).1
  have hwp := (mem_filter.mp hp).2
  have hpa : p ≠ a := by
    intro he
    subst p
    exact hwMissA (hSym w a hwp)
  have hpType := hTypes p hpT hpa
  have hpH := hTH hpT
  have hxp : ¬ Bare G x p := by
    intro hxp
    exact hwBare.2 ⟨ p, hxp.1.symm, hwp.1.symm ⟩
  have hOldGrade : ∀ z ∈ bareRow G p ∩ H, bareDegree G z ≤ 9 := by
    intro z hz
    have hzB := (mem_inter.mp hz).1
    have hzH := (mem_inter.mp hz).2
    have hpz := (mem_filter.mp hzB).2
    have hzT : z ∉ T := by
      intro hzT
      exact (hTind hpT hzT hpz.1.ne) hpz.1
    have hzU : z ∈ U := mem_sdiff.mpr ⟨ hzH, hzT ⟩
    have hzx : z ≠ x := by
      intro he
      subst z
      exact hxp (hSym p x hpz)
    exact rank_twelve_three_p_a_exception_unique_exterior_ten c hH hAlpha hSpokes
      hTH hT4 haT huT huI hwU hwCross hCross haTwo hI hI12 hSelected hxU hx10 hzU hzx
  obtain ⟨ J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal ⟩ :=
    rank_twelve_three_p_five_spoke_seven_high_successor c hH hAlpha hSpokes hpH hpType.1 hpType.2 hOldGrade
  have hpJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) p)
  have hNkeep : N ⊆ J := by
    intro z hz
    have hzU := (mem_filter.mp hz).1
    have hxz := (mem_filter.mp hz).2
    have hzH := (mem_sdiff.mp hzU).1
    by_cases hzw : z = w
    . subst z
      exact hKeep (mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hSym w p hwp ⟩, hzH ⟩)
    . have hzp := rank_twelve_three_p_complementary_pair_sees_missed_anchor hT4 hpT
        (hCross x hxU hxNe) (hCross z hzU hzw) hxp hxz
      exact hKeep (mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hSym z p hzp ⟩, hzH ⟩)
  have hwJ : w ∈ J := hNkeep hwN
  have hxJ : x ∉ J := by
    intro hxJ
    exact (hJ hxJ hwJ hwBare.1.ne) hwBare.1
  have hNoP : ∀ q ∈ T, q ≠ a → q ∉ J := by
    intro q hqT hqNe
    exact rank_twelve_three_p_seven_high_no_other_p c hH hAlpha hSpokes hTH hTind hT4
      haT hqT hqNe hTypes hpH hJ hJ11 hWidth (by omega)
  have hMpos : M.Nonempty := card_pos.mp (by omega)
  obtain ⟨ b, hbM ⟩ := hMpos
  have hbNe := ne_of_mem_erase hbM
  have hbN := mem_of_mem_erase hbM
  have hbU := (mem_filter.mp hbN).1
  have hxb := (mem_filter.mp hbN).2
  have hba := rank_twelve_three_p_complementary_pair_sees_missed_anchor hT4 haT
    (hCross x hxU hxNe) (hCross b hbU hbNe) hxMissA hxb
  have hbJ := hNkeep hbN
  have haJ : a ∉ J := by
    intro haJ
    exact (hJ hbJ haJ hba.1.ne) hba.1
  have hTnone : J ∩ T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    have hqJ := (mem_inter.mp hq).1
    have hqT := (mem_inter.mp hq).2
    by_cases he : q = a
    . subst q; exact haJ hqJ
    . exact (hNoP q hqT he) hqJ
  have hWgrade : ∀ z ∈ J ∩ U, bareDegree G z ≤ 9 := by
    intro z hz
    have hzJ := (mem_inter.mp hz).1
    have hzU := (mem_inter.mp hz).2
    have hzx : z ≠ x := by intro he; subst z; exact hxJ hzJ
    exact rank_twelve_three_p_a_exception_unique_exterior_ten c hH hAlpha hSpokes
      hTH hT4 haT huT huI hwU hwCross hCross haTwo hI hI12 hSelected hxU hx10 hzU hzx
  have hThree : bareContacts G (J ∩ U) x = 3 := by
    have he : (J ∩ U).filter (Bare G x) = N := by
      ext z
      simp only [N, mem_filter, mem_inter]
      constructor
      . intro hz; exact ⟨ hz.1.2, hz.2 ⟩
      . intro hz; exact ⟨ ⟨ hNkeep (mem_filter.mpr hz), hz.1 ⟩, hz.2 ⟩
    unfold bareContacts
    rw [he]
    exact hN3
  have hU9 : U.card = 9 := by
    change (H \ T).card = 9
    rw [card_sdiff_of_subset hTH, hH, hT4]
  have hSJ : J ∩ H = J ∩ U := by
    ext z
    simp only [U, mem_inter, mem_sdiff]
    constructor
    . intro hz
      have hzT : z ∉ T := by
        intro hzT
        have hzEmpty : z ∈ J ∩ T := mem_inter.mpr ⟨ hz.1, hzT ⟩
        rw [hTnone] at hzEmpty
        simpa using hzEmpty
      exact ⟨ hz.1, hz.2, hzT ⟩
    . intro hz; exact ⟨ hz.1, hz.2.1 ⟩
  have hW7 : (J ∩ U).card = 7 := by rw [← hSJ]; exact hWidth
  have hO2 : (U \ J).card = 2 := by
    have hc := card_sdiff_add_card_inter U J
    rw [inter_comm U J, hW7, hU9] at hc
    omega
  have hxO : x ∈ U \ J := mem_sdiff.mpr ⟨ hxU, hxJ ⟩
  have hYpos : ((U \ J).erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hxO, hO2]; omega)
  obtain ⟨ y, hy ⟩ := hYpos
  have hyx := ne_of_mem_erase hy
  have hyO := mem_of_mem_erase hy
  exact rank_twelve_three_p_a_eleven_two_omitted_three_links_impossible c hH hAlpha hSpokes
    hTH hpT hpJ hwU hwCross hCross hJ hJ11 (by omega) hTnone hWgrade hxU
    (mem_sdiff.mp hyO).1 (mem_sdiff.mp hyO).2 hyx hThree

#print axioms rank_twelve_three_p_a_exception_impossible
end Erdos151.Order67
