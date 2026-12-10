import Order67ThirteenHighTenSevenGradeEightDegree
import Order67TwelveHighElevenSevenConeGradeNine
import Order67ThirteenHighTenSlotEquality

/-! A bare-degree-nine mate of a `(7,8)` high has ordinary degree exactly eleven. -/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open AtMostFiveHigh (fiber oneContact sum_fiber_sizes)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem thirteen_ten_grade_eight_mate_degree_eq_eleven
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H)
    (hc : spokes G H v = 7) (hbv : bareDegree G v = 8) (huv : Bare G v u)
    (hbu : bareDegree G u = 9) : G.degree u = 11 := by
  classical
  have hLower := thirteen_ten_seven_spoke_grade_eight_degree_ge_eleven
    hG hNo14 hAlpha hLow hB hH hv hu hc hbv huv
  let M := Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u
  have hMCount := Erdos151.Order67.TwelveHighEleven.nonbare_ord_card (G := G) u
  have hMCount' : M.card + 9 = G.degree u := by
    simpa [M, hbu] using hMCount
  have hMNoTriangle :=
    Erdos151.Order67.TwelveHighEleven.nonbare_ord_no_triangle (G := G) hG u
  have hMclique : G.IsClique (M : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hxyAdj
    let T : Finset (Fin 67) := insert x {y}
    have hTind : G.IsIndepSet T := by
      intro a ha b hb hab hAdj
      change a ∈ insert x ({y} : Finset (Fin 67)) at ha
      change b ∈ insert x ({y} : Finset (Fin 67)) at hb
      rcases Finset.mem_insert.mp ha with hax | ha
      · subst a
        rcases Finset.mem_insert.mp hb with hbx | hb
        · exact hab hbx.symm
        · have hby : b = y := Finset.mem_singleton.mp hb
          subst b
          exact hxyAdj hAdj
      · have hay : a = y := Finset.mem_singleton.mp ha
        subst a
        rcases Finset.mem_insert.mp hb with hbx | hb
        · subst b
          exact hxyAdj hAdj.symm
        · have hby : b = y := Finset.mem_singleton.mp hb
          subst b
          exact hab rfl
    have hTsub : T ⊆ M := by
      intro z hz
      change z ∈ insert x ({y} : Finset (Fin 67)) at hz
      rcases Finset.mem_insert.mp hz with hzx | hz
      · subst z
        exact hx
      · have hzy : z = y := Finset.mem_singleton.mp hz
        subst z
        exact hy
    obtain ⟨hUnionInd, hDisjoint⟩ :=
      Erdos151.Order67.TwelveHighEleven.bare_row_union_nonbare_independent
        (G := G) hTind hTsub
    have hUnionCard : (Erdos151.Order67.ManyHigh.bareRow G u ∪ T).card = 11 := by
      rw [card_union_of_disjoint hDisjoint,
        Erdos151.Order67.TwelveHighUpper.bare_row_card, hbu]
      simp [T, hxy]
    have hBound : (Erdos151.Order67.ManyHigh.bareRow G u ∪ T).card ≤ G.indepNum :=
      hUnionInd.card_le_indepNum
    rw [hAlpha] at hBound
    omega
  have hMle : M.card ≤ 2 := by
    by_contra! hlarge
    obtain ⟨T, hTM, hT3⟩ := exists_subset_card_eq (show 3 ≤ M.card by omega)
    have hTclique : G.IsNClique 3 T := ⟨hMclique.subset (coe_subset.mpr hTM), hT3⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, hEq⟩ := is3Clique_iff.mp hTclique
    exact hMNoTriangle (coe_subset.mpr hTM) hTclique
  omega

#print axioms thirteen_ten_grade_eight_mate_degree_eq_eleven

open Classical in
theorem thirteen_ten_grade_eight_twelve_low_slot_profile
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H)
    (hc : spokes G H v = 7) (hbv : bareDegree G v = 8) (huv : Bare G v u)
    (hbu : bareDegree G u = 9)
    (hLowPriv : 12 ≤ ∑ a ∈ univ.filter (Bare G v),
      (fiber G (univ.filter (Bare G v)) (lows H \ univ.filter (Bare G v)) a).card) :
    let A := univ.filter (Bare G v)
    let L : Fin 67 → ℕ := fun a => (fiber G A (lows H \ A) a).card
    let U : Fin 67 → ℕ := fun a => (fiber G A (H \ A) a).card
    (∑ a ∈ A, L a) = 12 ∧ (A.filter (fun a => L a = 0)).card = 2 ∧
      ∀ a ∈ A, U a = if L a = 0 then 5 else 0 := by
  classical
  let A := univ.filter (Bare G v)
  let L : Fin 67 → ℕ := fun a => (fiber G A (lows H \ A) a).card
  let U : Fin 67 → ℕ := fun a => (fiber G A (H \ A) a).card
  have hA8 : A.card = 8 := by simpa [A, bareDegree] using hbv
  have hFPart (a : Fin 67) : (fiber G A (univ \ A) a).card = L a + U a := by
    have hEq : fiber G A (univ \ A) a =
        fiber G A (lows H \ A) a ∪ fiber G A (H \ A) a := by
      ext x
      simp only [fiber, lows, mem_filter, mem_union, mem_sdiff, mem_univ, true_and]
      tauto
    have hDisj : Disjoint (fiber G A (lows H \ A) a) (fiber G A (H \ A) a) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).2
        (mem_sdiff.mp (mem_filter.mp hy).1).1
    rw [hEq, card_union_of_disjoint hDisj]
  have hPrivEq : (oneContact G A (univ \ A)).card = ∑ a ∈ A, (L a + U a) := by
    rw [← sum_fiber_sizes G A (univ \ A)]
    exact sum_congr rfl (fun a _ => hFPart a)
  have hPrivate : 22 ≤ (∑ a ∈ A, L a) + ∑ a ∈ A, U a := by
    have hDegree := thirteen_ten_grade_eight_mate_degree_eq_eleven
      hG hNo14 hAlpha hLow hB hH hv hu hc hbv huv hbu
    have hLower := thirteen_ten_seven_spoke_grade_eight_private_lower
      hG hNo14 hAlpha hLow hB hv hu hc hbv huv
    rw [hDegree] at hLower
    have hEqSum : (∑ a ∈ A, (L a + U a)) =
        (∑ a ∈ A, L a) + ∑ a ∈ A, U a := sum_add_distrib
    rw [hPrivEq, hEqSum] at hLower
    omega
  have hSlots := thirteen_ten_seven_spoke_grade_eight_high_slots
    hG hNo14 hAlpha hLow hB hv hu hc hbv huv
  have hSlots' : (∀ a ∈ A, L a ≤ 2) ∧
      (∀ a ∈ A, L a = 2 → U a = 0) ∧
      (∀ a ∈ A, L a = 1 → U a ≤ 2) ∧
      (∀ a ∈ A, L a = 0 → U a ≤ 5) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha
      simpa [A, L] using hSlots.1 a (by simpa [A] using ha)
    · intro a ha hLa
      simpa [A, L, U] using hSlots.2.1 a (by simpa [A] using ha) (by simpa [L] using hLa)
    · intro a ha hLa
      simpa [A, L, U] using hSlots.2.2.1 a (by simpa [A] using ha) (by simpa [L] using hLa)
    · intro a ha hLa
      simpa [A, L, U] using hSlots.2.2.2 a (by simpa [A] using ha) (by simpa [L] using hLa)
  obtain ⟨hL2, hU0, hU1, hU5⟩ := hSlots'
  have hProfile := thirteen_ten_twelve_private_lows_slot_equality
    A L U hA8 hL2 hU0 hU1 hU5 (by simpa [A, L] using hLowPriv) hPrivate
  simpa [A, L, U] using hProfile

#print axioms thirteen_ten_grade_eight_twelve_low_slot_profile

end

end Erdos151.Order67.ElevenHighThirteen
