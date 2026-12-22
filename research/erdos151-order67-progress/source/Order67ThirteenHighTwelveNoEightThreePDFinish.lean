import Order67ThirteenHighTwelveNoEightThreePSevenHighNoAnchor

/-! Exclusion of the three-(10,5), one-(9,6) two-crossing profile. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_three_p_d_impossible
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hTind : G.IsIndepSet T) (hT4 : T.card = 4)
    (hdT : d ∈ T) (hd9 : bareDegree G d = 9) (hd6 : spokes G H d = 6)
    (hP3 : ((T.erase d).filter (fun z => bareDegree G z = 10)).card = 3)
    (hTypes : ∀ z ∈ T, z ≠ d → bareDegree G z = 10 ∧ spokes G H z = 5)
    (hCross : ∀ z ∈ H \ T, bareContacts G T z = 2) : False := by
  have hGrade := rank_twelve_three_p_d_exterior_grade_le_nine c hH hAlpha hSpokes
    hTH hTind hT4 hdT hd9 hd6 hP3 hTypes hCross
  have hPN : ((T.erase d).filter (fun z => bareDegree G z = 10)).Nonempty := card_pos.mp (by omega)
  obtain ⟨ p, hp ⟩ := hPN
  have hpE := (mem_filter.mp hp).1
  have hpNe := ne_of_mem_erase hpE
  have hpT := mem_of_mem_erase hpE
  have hpH := hTH hpT
  have hpType := hTypes p hpT hpNe
  have hOldGrade : ∀ x ∈ bareRow G p ∩ H, bareDegree G x ≤ 9 := by
    intro x hx
    have hxB := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hpx := (mem_filter.mp hxB).2
    have hxT : x ∉ T := by
      intro hxT
      exact (hTind hpT hxT hpx.1.ne) hpx.1
    exact hGrade x (mem_sdiff.mpr ⟨ hxH, hxT ⟩)
  obtain ⟨ I, hI, hLocal, hI11, hWidth, hKeep, hRet, hTotal ⟩ :=
    rank_twelve_three_p_five_spoke_seven_high_successor c hH hAlpha hSpokes hpH hpType.1 hpType.2 hOldGrade
  have hpI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) p)
  have hNoP : ∀ q ∈ T, q ≠ d → q ∉ I := by
    intro q hqT hqNe
    exact rank_twelve_three_p_seven_high_no_other_p c hH hAlpha hSpokes hTH hTind hT4
      hdT hqT hqNe hTypes hpH hI hI11 hWidth (by omega)
  have hSelected : I ∩ T ⊆ ({d} : Finset (Fin 67)) := by
    intro q hq
    have hqI := (mem_inter.mp hq).1
    have hqT := (mem_inter.mp hq).2
    by_cases he : q = d
    . simp [he]
    . exact False.elim ((hNoP q hqT he) hqI)
  have hdMany : 3 ≤ bareContacts G (H \ T) d := by
    have he : (H \ T).filter (Bare G d) = bareRow G d ∩ H := by
      ext z
      simp only [mem_filter, mem_sdiff, mem_inter, bareRow, mem_univ, true_and]
      constructor
      . intro hz; exact ⟨ hz.2, hz.1.1 ⟩
      . intro hz
        have hzT : z ∉ T := by
          intro hzT
          exact (hTind hdT hzT hz.1.1.ne) hz.1.1
        exact ⟨ ⟨ hz.2, hzT ⟩, hz.1 ⟩
    have hc := (bare_row_cut (G := G) (H := H) d).1
    unfold bareContacts
    rw [he]
    omega
  have hdI : d ∉ I := by
    intro hdI
    exact rank_twelve_three_p_retained_eleven_no_selected_d c hH hAlpha hSpokes
      hTH hpT hpI hdT hdI hd9 hd6 hdMany hCross hGrade hI hI11 (by omega) hSelected
  have hTnone : I ∩ T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    have hqI := (mem_inter.mp hq).1
    have hqT := (mem_inter.mp hq).2
    by_cases he : q = d
    . subst q; exact hdI hqI
    . exact (hNoP q hqT he) hqI
  exact rank_twelve_three_p_seven_high_no_anchor_impossible c hH hAlpha hSpokes
    hTH hT4 hpT hpI hI hLocal hI11 (by omega) hWidth hTnone hCross hGrade

#print axioms rank_twelve_no_eight_three_p_d_impossible
end Erdos151.Order67
