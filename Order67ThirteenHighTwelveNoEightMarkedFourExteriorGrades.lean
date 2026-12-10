import Order67ThirteenHighTwelveNoEightMarkedFourNoLarge

/-! Marked-four profiles force grade at most nine on every exterior high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
private theorem marked_four_anchor_exterior_contacts
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {x : Fin 67}
    (hTH : T ⊆ H) (hTind : G.IsIndepSet T) (hxT : x ∈ T) :
    bareContacts G (H \ T) x + spokes G H x = bareDegree G x := by
  have hEq : (H \ T).filter (Bare G x) = bareRow G x ∩ H := by
    ext z
    simp only [mem_filter, mem_sdiff, mem_inter, bareRow, mem_univ, true_and]
    constructor
    . intro hz; exact ⟨ hz.2, hz.1.1 ⟩
    . intro hz
      have hzT : z ∉ T := by
        intro hzT
        exact (hTind hxT hzT hz.1.1.ne) hz.1.1
      exact ⟨ ⟨ hz.2, hzT ⟩, hz.1 ⟩
  have hc := (bare_row_cut (G := G) (H := H) x).1
  unfold bareContacts
  rw [hEq]
  exact hc

open Classical in
theorem rank_twelve_marked_four_exterior_grade_le_nine
    {G : SimpleGraph (Fin 67)} {H T K : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hTind : G.IsIndepSet T) (hT4 : T.card = 4)
    (huT : u ∈ T) (hu10 : bareDegree G u = 10) (hu4 : spokes G H u = 4)
    (hThree : (T.filter (fun z => bareDegree G z = 10)).card = 3)
    (hP5 : ∀ z ∈ (T.filter (fun z => bareDegree G z = 10)).erase u, spokes G H z = 5)
    (hA : ∀ z ∈ T.filter (fun z => bareDegree G z ≠ 10), bareDegree G z = 9 ∧ spokes G H z = 7)
    (hCross : ∀ z ∈ H \ T, bareContacts G T z = 2)
    (hK : G.IsIndepSet K) (hK12 : K.card = 12) :
    ∀ z ∈ H \ T, bareDegree G z ≤ 9 := by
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
  have haRow := marked_four_anchor_exterior_contacts hTH hTind haT
  have haTwo : bareContacts G (H \ T) a = 2 := by omega
  have huK : u ∉ K := by
    intro huK
    have hp := rank_twelve_maximum_selected_high_profile c hH hAlpha hSpokes hK hK12 u (mem_inter.mpr ⟨ huK, hTH huT ⟩)
    omega
  have hSelected : K ∩ T ⊆ ({a} : Finset (Fin 67)) := by
    intro p hp
    have hpK := (mem_inter.mp hp).1
    have hpT := (mem_inter.mp hp).2
    by_cases hpa : p = a
    . simpa [hpa]
    . have hp10 := hOtherGrade p hpT hpa
      have hpu : p ≠ u := by intro he; subst p; exact huK hpK
      have hp5 := hP5 p (mem_erase.mpr ⟨ hpu, mem_filter.mpr ⟨ hpT, hp10 ⟩ ⟩)
      have hpRow := marked_four_anchor_exterior_contacts hTH hTind hpT
      have hpMany : 3 ≤ bareContacts G (H \ T) p := by omega
      have hOther : ∀ z ∈ T, z ≠ p → z ≠ a → spokes G H z ≤ 6 := by
        intro z hz hzp hza
        by_cases hzu : z = u
        . subst z; omega
        . have hz10 := hOtherGrade z hz hza
          have hz5 := hP5 z (mem_erase.mpr ⟨ hzu, mem_filter.mpr ⟨ hz, hz10 ⟩ ⟩)
          omega
      exact False.elim ((rank_twelve_marked_four_no_selected_five_spoke_anchor c hH hAlpha hSpokes
        hTH huT hpT haT (by omega) hp5 hOther hCross hpMany (by omega) hK hK12) hpK)
  intro z hz
  have hSmall := rank_twelve_marked_four_no_large_internal c hH hAlpha hSpokes
    hTH hT4 haT huT huK hCross haTwo hK hK12 hSelected hz
  exact (rank_twelve_marked_four_small_internal_cost c hH hAlpha hSpokes
    hTH (mem_sdiff.mp hz).1 (hCross z hz) hSmall).1

#print axioms rank_twelve_marked_four_exterior_grade_le_nine
end Erdos151.Order67
