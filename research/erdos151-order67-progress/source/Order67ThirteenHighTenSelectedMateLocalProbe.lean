import Order67ThirteenHighTenMAtMostTwoSelectedMate
import Order67TwelveHighElevenSevenConeGradeNine

/-! Local ordinary-neighbor probe for the selected-seven mate. -/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)}

open Classical in
theorem thirteen_ten_high_degree_eleven_bare_eight_local_probe
    (hG : G.CliqueFree 4) {u : Fin 67}
    (hDegree : 11 ≤ G.degree u) (hBare : bareDegree G u ≤ 8) :
    ∃ T : Finset (Fin 67),
      T ⊆ Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u ∧
      T.card = 2 ∧ G.IsIndepSet T ∧
      G.IsIndepSet
        (((Erdos151.Order67.ManyHigh.bareRow G u : Finset (Fin 67)) : Set (Fin 67)) ∪
          (T : Set (Fin 67))) ∧
      (Erdos151.Order67.ManyHigh.bareRow G u ∪ T).card = bareDegree G u + 2 := by
  let M := Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u
  have hCount := Erdos151.Order67.TwelveHighEleven.nonbare_ord_card (G := G) u
  have hM : 3 ≤ M.card := by
    dsimp [M] at hCount ⊢
    omega
  have hNoTri := Erdos151.Order67.TwelveHighEleven.nonbare_ord_no_triangle
    (G := G) hG u
  obtain ⟨Q, hQSub, hQCard⟩ := exists_subset_card_eq hM
  have hPair : ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra h
    push Not at h
    have hClique : G.IsClique (Q : Set (Fin 67)) := by
      intro x hx y hy hxy
      exact h x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy
    have hNClique : G.IsNClique 3 Q := ⟨hClique, hQCard⟩
    exact hNoTri (coe_subset.mpr hQSub) hNClique
  obtain ⟨x, hxQ, y, hyQ, hxy, hxyAdj⟩ := hPair
  let T : Finset (Fin 67) := insert x {y}
  have hTSub : T ⊆ M := by
    intro z hz
    dsimp [T] at hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hQSub hxQ
    · have hz : z = y := mem_singleton.mp hz
      subst z
      exact hQSub hyQ
  have hTCard : T.card = 2 := by simp [T, hxy]
  have hTInd : G.IsIndepSet T := by
    intro a ha b hb hab hadj
    dsimp [T] at ha hb
    rcases mem_insert.mp ha with hax | ha
    · subst a
      rcases mem_insert.mp hb with hbx | hb
      · subst b
        exact hab rfl
      · have hby : b = y := mem_singleton.mp hb
        subst b
        exact hxyAdj hadj
    · have hay : a = y := mem_singleton.mp ha
      subst a
      rcases mem_insert.mp hb with hbx | hb
      · subst b
        exact hxyAdj hadj.symm
      · have hby : b = y := mem_singleton.mp hb
        subst b
        exact hab rfl
  obtain ⟨hUnionInd, hDisjoint⟩ :=
    Erdos151.Order67.TwelveHighEleven.bare_row_union_nonbare_independent
      (G := G) hTInd hTSub
  have hUnionCard :
      (Erdos151.Order67.ManyHigh.bareRow G u ∪ T).card = bareDegree G u + 2 := by
    rw [card_union_of_disjoint hDisjoint,
      Erdos151.Order67.TwelveHighUpper.bare_row_card, hTCard]
  refine ⟨T, hTSub, hTCard, hTInd, ?_, hUnionCard⟩
  simpa using hUnionInd

#print axioms thirteen_ten_high_degree_eleven_bare_eight_local_probe

end Erdos151.Order67.ElevenHighThirteen
