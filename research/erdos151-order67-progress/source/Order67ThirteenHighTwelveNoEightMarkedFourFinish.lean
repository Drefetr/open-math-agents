import Order67ThirteenHighTwelveNoEightMarkedFourProbe

/-! Exclusion of the exact marked four-high ten profile. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_marked_four_impossible
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hTind : G.IsIndepSet T) (hT4 : T.card = 4)
    (huT : u ∈ T) (hu10 : bareDegree G u = 10) (hu4 : spokes G H u = 4)
    (hThree : (T.filter (fun z => bareDegree G z = 10)).card = 3)
    (hP5 : ∀ z ∈ (T.filter (fun z => bareDegree G z = 10)).erase u, spokes G H z = 5)
    (hA : ∀ z ∈ T.filter (fun z => bareDegree G z ≠ 10), bareDegree G z = 9 ∧ spokes G H z = 7)
    (hCross : ∀ z ∈ H \ T, bareContacts G T z = 2) : False := by
  let P := T.filter (fun z => bareDegree G z = 10)
  let A := T \ P
  have hPsub : P ⊆ T := filter_subset _ _
  have hAc : A.card = 1 := by
    change (T \ P).card = 1
    rw [card_sdiff_of_subset hPsub]
    change P.card = 3 at hThree
    omega
  obtain ⟨ a, haA ⟩ := card_pos.mp (by omega : 0 < A.card)
  have haT := (mem_sdiff.mp haA).1
  have haNot := (mem_sdiff.mp haA).2
  have haNe : bareDegree G a ≠ 10 := by
    intro he
    exact haNot (mem_filter.mpr ⟨ haT, he ⟩)
  have haProfile := hA a (mem_filter.mpr ⟨ haT, haNe ⟩)
  have hAeq : A = {a} := eq_of_subset_of_card_le (singleton_subset_iff.mpr haA) (by simp [hAc]) |>.symm
  have hOtherGrade : ∀ z ∈ T, z ≠ a → bareDegree G z = 10 := by
    intro z hz hza
    by_contra hz10
    have hzA : z ∈ A := mem_sdiff.mpr ⟨ hz, fun hp => hz10 (mem_filter.mp hp).2 ⟩
    rw [hAeq] at hzA
    exact hza (by simpa using hzA)
  obtain ⟨ K, hMax ⟩ := G.exists_isNIndepSet_indepNum
  have hK : G.IsIndepSet K := hMax.isIndepSet
  have hK12 : K.card = 12 := hMax.card_eq.trans hAlpha
  have hGrade := rank_twelve_marked_four_exterior_grade_le_nine c hH hAlpha hSpokes
    hTH hTind hT4 huT hu10 hu4 hThree hP5 hA hCross hK hK12
  have hTypes : ∀ z ∈ T, z ≠ a → spokes G H z ≤ 5 := by
    intro z hz hza
    by_cases hzu : z = u
    . subst z; omega
    . have hz10 := hOtherGrade z hz hza
      have hz5 := hP5 z (mem_erase.mpr ⟨ hzu, mem_filter.mpr ⟨ hz, hz10 ⟩ ⟩)
      omega
  have hRows : ∀ p ∈ T, spokes G H p = 5 → 1 ≤ bareContacts G (H \ T) p := by
    intro p hp hp5
    have hpa : p ≠ a := by intro he; subst p; omega
    have hp10 := hOtherGrade p hp hpa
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
    have hRow : bareContacts G (H \ T) p + spokes G H p = bareDegree G p := by
      unfold bareContacts
      rw [he]
      exact hc
    omega
  exact rank_twelve_marked_four_probe_contradiction c hH hAlpha hSpokes
    hTH hTind hT4 haT haProfile.1 haProfile.2 hTypes hRows hCross hGrade

#print axioms rank_twelve_no_eight_marked_four_impossible
end Erdos151.Order67
