import Order67ThirteenHighTwelveNoEightThreePAFinish

/-! The tight four-high local ten for a (9,7) probe is impossible. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_seven_no_retained_local_ten
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card = 4) (hKeep : (bareRow G v ∩ H) ⊆ I)
    (hRet : 6 ≤ bareContacts G (I \ H) v) (hTotal : 8 ≤ bareContacts G I v) : False := by
  let T := I ∩ H
  let P := T.filter (fun z => bareDegree G z = 10)
  let A := T \ P
  have hProfile := rank_twelve_no_eight_nine_seven_local_ten_remaining_profile c hH hAlpha hSpokes
    hvH hv9 hv7 hI hLocal hI10 hWidth hKeep hRet hTotal
  have hP3 : P.card = 3 := hProfile.1
  have hA1 : A.card = 1 := by
    change (T \ P).card = 1
    rw [card_sdiff_of_subset (filter_subset _ _), hP3, hWidth]
  obtain ⟨ a, haA ⟩ := card_pos.mp (by omega : 0 < A.card)
  have haT := (mem_sdiff.mp haA).1
  have haP := (mem_sdiff.mp haA).2
  have haNe : bareDegree G a ≠ 10 := fun he => haP (mem_filter.mpr ⟨ haT, he ⟩)
  have haType := hProfile.2.2.1 a (mem_filter.mpr ⟨ haT, haNe ⟩)
  have hAeq : A = {a} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr haA) (by simp [hA1])).symm
  have hTypes : ∀ z ∈ T, z ≠ a → bareDegree G z = 10 ∧ spokes G H z = 5 := by
    intro z hz hza
    have hzP : z ∈ P := by
      by_contra hn
      have hzA : z ∈ A := mem_sdiff.mpr ⟨ hz, hn ⟩
      rw [hAeq] at hzA
      exact hza (by simpa using hzA)
    exact ⟨ (mem_filter.mp hzP).2, hProfile.2.1 z hzP ⟩
  have hTH : T ⊆ H := inter_subset_right
  have hTind : G.IsIndepSet T := by
    intro x hx y hy hxy
    exact hI (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxy
  have hCenter : bareContacts G T v = 2 := by
    have he : T.filter (Bare G v) = bareRow G v ∩ H := by
      ext x
      simp only [T, mem_filter, mem_inter, bareRow, mem_univ, true_and]
      constructor
      . intro hx; exact ⟨ hx.2, hx.1.2 ⟩
      . intro hx
        exact ⟨ ⟨ hKeep (mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hx.1 ⟩, hx.2 ⟩), hx.2 ⟩, hx.1 ⟩
    unfold bareContacts
    rw [he]
    have hc := (bare_row_cut (G := G) (H := H) v).1
    omega
  have hCrossRange : ∀ y ∈ H \ T, 1 ≤ bareContacts G T y ∧ bareContacts G T y ≤ 2 := by
    intro y hy
    have hyH := (mem_sdiff.mp hy).1
    have hyT := (mem_sdiff.mp hy).2
    have hyI : y ∉ I := fun hyI => hyT (mem_inter.mpr ⟨ hyI, hyH ⟩)
    by_cases he : y = v
    . subst y; omega
    . have hc := rank_twelve_no_eight_nine_seven_local_ten_crossing_budget c hH hAlpha hSpokes
        hvH hI hLocal hI10 hWidth hRet hTotal hyH hyI he
      change 1 ≤ bareContacts G T y ∧ bareContacts G T y ≤ 2
      exact ⟨ hc.1, hc.2.1 ⟩
  have haI := (mem_inter.mp haT).1
  have haH := (mem_inter.mp haT).2
  rcases haType.2 with ha6 | ha7
  . have hCrossD : ∀ y ∈ H \ T, bareContacts G T y = 2 := by
      intro y hy
      have hyH := (mem_sdiff.mp hy).1
      have hyT := (mem_sdiff.mp hy).2
      have hyI : y ∉ I := fun hyI => hyT (mem_inter.mpr ⟨ hyI, hyH ⟩)
      by_cases he : y = v
      . subst y; exact hCenter
      . exact rank_twelve_no_eight_nine_seven_local_ten_d_crossings c hH hAlpha hSpokes
          hvH hI hLocal hI10 hWidth hRet hTotal haI haH haType.1 ha6 hyH hyI he
    have hP3' : ((T.erase a).filter (fun z => bareDegree G z = 10)).card = 3 := by
      have he : (T.erase a).filter (fun z => bareDegree G z = 10) = T.erase a := by
        apply filter_eq_self.mpr
        intro z hz
        exact (hTypes z (mem_of_mem_erase hz) (ne_of_mem_erase hz)).1
      rw [he, card_erase_of_mem haT, hWidth]
    exact rank_twelve_no_eight_three_p_d_impossible c hH hAlpha hSpokes hTH hTind hWidth
      haT haType.1 ha6 hP3' hTypes hCrossD
  . let F := (H \ T).filter (fun y => bareContacts G T y = 1)
    have hF1 : F.card = 1 := rank_twelve_no_eight_nine_seven_local_ten_a_unique_singleton
      c hH hAlpha hSpokes hvH hv9 hv7 hI hLocal hI10 hWidth hKeep hRet hTotal haI haH haType.1 ha7
    obtain ⟨ w, hwF ⟩ := card_pos.mp (by omega : 0 < F.card)
    have hwU := (mem_filter.mp hwF).1
    have hwCross := (mem_filter.mp hwF).2
    have hFeq : F = {w} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hwF) (by simp [hF1])).symm
    have hCrossA : ∀ z ∈ H \ T, z ≠ w → bareContacts G T z = 2 := by
      intro z hz hzw
      have hr := hCrossRange z hz
      have hn : bareContacts G T z ≠ 1 := by
        intro he
        have hzF : z ∈ F := mem_filter.mpr ⟨ hz, he ⟩
        rw [hFeq] at hzF
        exact hzw (by simpa using hzF)
      omega
    exact rank_twelve_no_eight_three_p_a_impossible c hH hAlpha hSpokes hTH hTind hWidth
      haT haType.1 ha7 hTypes hwU hwCross hCrossA

#print axioms rank_twelve_no_eight_nine_seven_no_retained_local_ten
end Erdos151.Order67
