import Order67ThirteenHighTwelveNoEightThreePANoExteriorTenFinish

/-! Exclusion of the three-(10,5), one-(9,7) singleton-crossing profile. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_three_p_a_impossible
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {a w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hTind : G.IsIndepSet T) (hT4 : T.card = 4)
    (haT : a ∈ T) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (hTypes : ∀ z ∈ T, z ≠ a → bareDegree G z = 10 ∧ spokes G H z = 5)
    (hwU : w ∈ H \ T) (hwCross : bareContacts G T w = 1)
    (hCross : ∀ z ∈ H \ T, z ≠ w → bareContacts G T z = 2) : False := by
  let P := T.erase a
  have hP3 : P.card = 3 := by change (T.erase a).card = 3; rw [card_erase_of_mem haT, hT4]
  have hPpos : P.Nonempty := card_pos.mp (by omega)
  obtain ⟨ p, hp ⟩ := hPpos
  have hpNe := ne_of_mem_erase hp
  have hpT := mem_of_mem_erase hp
  have hQpos : (P.erase p).Nonempty := card_pos.mp (by rw [card_erase_of_mem hp, hP3]; omega)
  obtain ⟨ q, hq ⟩ := hQpos
  have hqp := ne_of_mem_erase hq
  have hqP := mem_of_mem_erase hq
  have hqNe := ne_of_mem_erase hqP
  have hqT := mem_of_mem_erase hqP
  have hRow : ∀ z ∈ T, bareContacts G (H \ T) z + spokes G H z = bareDegree G z := by
    intro z hz
    have he : (H \ T).filter (Bare G z) = bareRow G z ∩ H := by
      ext y
      simp only [mem_filter, mem_sdiff, mem_inter, bareRow, mem_univ, true_and]
      constructor
      . intro hy; exact ⟨ hy.2, hy.1.1 ⟩
      . intro hy
        have hyT : y ∉ T := by
          intro hyT
          exact (hTind hz hyT hy.1.1.ne) hy.1.1
        exact ⟨ ⟨ hy.2, hyT ⟩, hy.1 ⟩
    have hc := (bare_row_cut (G := G) (H := H) z).1
    unfold bareContacts
    rw [he]
    exact hc
  have haTwo : bareContacts G (H \ T) a = 2 := by have hr := hRow a haT; omega
  have haFew : bareContacts G (H \ T) a ≤ 2 := by omega
  obtain ⟨ I, hMax ⟩ := G.exists_isNIndepSet_indepNum
  have hI : G.IsIndepSet I := hMax.isIndepSet
  have hI12 : I.card = 12 := hMax.card_eq.trans hAlpha
  have hNoPAt : ∀ r ∈ T, r ≠ a → ∀ t ∈ T, t ≠ a → t ≠ r → r ∉ I := by
    intro r hrT hra t htT hta htr
    have hrType := hTypes r hrT hra
    have htType := hTypes t htT hta
    have hrMany : 5 ≤ bareContacts G (H \ T) r := by have hr := hRow r hrT; omega
    have hOther : ∀ z ∈ T, z ≠ r → z ≠ a → spokes G H z ≤ 6 := by
      intro z hz hzr hza
      have hzType := hTypes z hz hza
      omega
    exact rank_twelve_three_p_a_maximum_no_selected_p c hH hAlpha hSpokes hTH haT hrT htT
      htr (by omega) hrType.2 hOther hwU hwCross hCross hrMany haFew hI hI12
  have hNoP : ∀ r ∈ T, r ≠ a → r ∉ I := by
    intro r hrT hra
    by_cases hrp : r = p
    . subst r
      exact hNoPAt p hpT hpNe q hqT hqNe hqp
    . exact hNoPAt r hrT hra p hpT hpNe (Ne.symm hrp)
  have hpI := hNoP p hpT hpNe
  have hSelected : I ∩ T ⊆ ({a} : Finset (Fin 67)) := by
    intro r hr
    have hrI := (mem_inter.mp hr).1
    have hrT := (mem_inter.mp hr).2
    by_cases he : r = a
    . simp [he]
    . exact False.elim ((hNoP r hrT he) hrI)
  by_cases hExists : ∃ x, x ∈ H \ T ∧ bareDegree G x = 10
  . obtain ⟨ x, hxU, hx10 ⟩ := hExists
    exact rank_twelve_three_p_a_exception_impossible c hH hAlpha hSpokes hTH hTind hT4
      haT hpT hpI hpNe hTypes hwU hwCross hCross haTwo hI hI12 hSelected hxU hx10
  . have hGrade : ∀ x ∈ H \ T, bareDegree G x ≤ 9 := by
      intro x hx
      have hb := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes (mem_sdiff.mp hx).1
      have hn : bareDegree G x ≠ 10 := fun he => hExists ⟨ x, hx, he ⟩
      omega
    have hP3 : ((T.erase a).filter (fun z => bareDegree G z = 10)).card = 3 := by
      have he : (T.erase a).filter (fun z => bareDegree G z = 10) = P := by
        apply filter_eq_self.mpr
        intro z hz
        exact (hTypes z (mem_of_mem_erase hz) (ne_of_mem_erase hz)).1
      rw [he, hP3]
    exact rank_twelve_no_eight_three_p_a_no_exterior_ten_impossible c hH hAlpha hSpokes
      hTH hTind hT4 haT hP3 hTypes hwU hCross haFew hGrade

#print axioms rank_twelve_no_eight_three_p_a_impossible
end Erdos151.Order67
