import Order67ThirteenHighTwelveNoEightThreePExteriorGrades

/-! Three P and one D force exterior grades at most nine. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_three_p_d_exterior_grade_le_nine
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hTind : G.IsIndepSet T) (hT4 : T.card = 4)
    (hdT : d ∈ T) (hd9 : bareDegree G d = 9) (hd6 : spokes G H d = 6)
    (hP3 : ((T.erase d).filter (fun z => bareDegree G z = 10)).card = 3)
    (hTypes : ∀ z ∈ T, z ≠ d → bareDegree G z = 10 ∧ spokes G H z = 5)
    (hCross : ∀ z ∈ H \ T, bareContacts G T z = 2) :
    ∀ x ∈ H \ T, bareDegree G x ≤ 9 := by
  have hRow : ∀ p ∈ T, bareContacts G (H \ T) p + spokes G H p = bareDegree G p := by
    intro p hp
    have he : (H \ T).filter (Bare G p) = bareRow G p ∩ H := by
      ext z
      simp only [mem_filter, mem_sdiff, mem_inter, bareRow, mem_univ, true_and]
      constructor
      . intro hz; exact ⟨ hz.2, hz.1.1 ⟩
      . intro hz
        have hzT : z ∉ T := by
          intro hzT
          exact (hTind hp hzT hz.1.1.ne) hz.1.1
        exact ⟨ ⟨ hz.2, hzT ⟩, hz.1 ⟩
    have hc := (bare_row_cut (G := G) (H := H) p).1
    unfold bareContacts
    rw [he]
    exact hc
  have hPN : ((T.erase d).filter (fun z => bareDegree G z = 10)).Nonempty := card_pos.mp (by omega)
  obtain ⟨ u, hu ⟩ := hPN
  have huE := (mem_filter.mp hu).1
  have huNe := ne_of_mem_erase huE
  have huT := mem_of_mem_erase huE
  have huType := hTypes u huT huNe
  obtain ⟨ I, hMax ⟩ := G.exists_isNIndepSet_indepNum
  have hI : G.IsIndepSet I := hMax.isIndepSet
  have hI12 : I.card = 12 := hMax.card_eq.trans hAlpha
  have hNoP : ∀ p ∈ T, p ≠ d → p ∉ I := by
    intro p hp hpNe
    have hpType := hTypes p hp hpNe
    have hpMany : 1 ≤ bareContacts G (H \ T) p := by have hr := hRow p hp; omega
    have hOther : ∀ z ∈ T, z ≠ p → z ≠ d → spokes G H z ≤ 6 := by
      intro z hz hzp hzd
      have hzType := hTypes z hz hzd
      omega
    exact rank_twelve_three_p_maximum_no_five_anchor c hH hAlpha hSpokes hTH hdT hp
      (Ne.symm hpNe) (by omega) hpType.2 hOther hCross hpMany hI hI12
  have huI : u ∉ I := hNoP u huT huNe
  have hSelected : I ∩ T ⊆ ({d} : Finset (Fin 67)) := by
    intro p hp
    have hpI := (mem_inter.mp hp).1
    have hpT := (mem_inter.mp hp).2
    by_cases he : p = d
    . simp [he]
    . exact False.elim ((hNoP p hpT he) hpI)
  have hdMany : 3 ≤ bareContacts G (H \ T) d := by have hr := hRow d hdT; omega
  have hdI : d ∉ I := by
    intro hdI
    exact rank_twelve_three_p_no_selected_six_anchor c hH hAlpha hSpokes hTH huT huI
      hdT hdI hd9 hd6 hdMany hCross hI hI12 hSelected
  have hTnone : I ∩ T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hpI := (mem_inter.mp hp).1
    have hpT := (mem_inter.mp hp).2
    by_cases he : p = d
    . subst p; exact hdI hpI
    . exact (hNoP p hpT he) hpI
  intro x hx
  exact rank_twelve_three_p_exterior_grade_le_nine c hH hAlpha hSpokes hTH huT huI
    hCross hI hI12 hTnone hx

#print axioms rank_twelve_three_p_d_exterior_grade_le_nine
end Erdos151.Order67
