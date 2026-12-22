import Order67ThirteenHighNineGradeEightBudget
import Order67ManyHighNineGradeNine

/-! The non-bare ordinary link of a grade-eight high at independence nine. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- The non-bare neighbours of a bare-degree-eight vertex form a clique. -/
theorem grade_eight_extra_clique
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 9) {u : Fin 67} (hu8 : bareDegree G u = 8) :
    ∀ x ∈ (G.neighborFinset u \ (univ.filter (Bare G u))),
      ∀ y ∈ (G.neighborFinset u \ (univ.filter (Bare G u))),
        x ≠ y → G.Adj x y := by
  classical
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let E := G.neighborFinset u \ B
  change ∀ x ∈ E, ∀ y ∈ E, x ≠ y → G.Adj x y
  have hB8 : B.card = 8 := hu8
  have hAdj (x : Fin 67) (hx : x ∈ E) : G.Adj u x :=
    (G.mem_neighborFinset u x).mp (mem_sdiff.mp hx).1
  have hNotBare (x : Fin 67) (hx : x ∈ E) : ¬ Bare G u x := fun hb =>
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, hb⟩)
  intro x hx y hy hxy
  by_contra hMiss
  let T : Finset (Fin 67) := insert x (singleton y)
  have hT : G.IsIndepSet T := by
    rw [show T = insert x (singleton y) from rfl]
    apply indep_insert_of_misses (by simp)
    intro z hz
    rw [mem_singleton.mp hz]
    exact hMiss
  have hExtra : ∀ v ∈ T, G.Adj u v ∧ ¬ Bare G u v := by
    intro v hv
    rw [show T = insert x (singleton y) from rfl] at hv
    rcases mem_insert.mp hv with hEq | hv
    · rw [hEq]
      exact ⟨hAdj x hx, hNotBare x hx⟩
    · rw [mem_singleton.mp hv]
      exact ⟨hAdj y hy, hNotBare y hy⟩
  have hInd := TenHighThirteen.bare_neighborhood_union_extra_independent hExtra hT
  change G.IsIndepSet (↑(B ∪ insert x (singleton y)) : Set (Fin 67)) at hInd
  have hxNotB : x ∉ B := (mem_sdiff.mp hx).2
  have hyNotB : y ∉ B := (mem_sdiff.mp hy).2
  have hDis : Disjoint B (insert x (singleton y)) := by
    apply Finset.disjoint_left.mpr
    intro z hzB hz
    rcases mem_insert.mp hz with hEq | hz
    · rw [hEq] at hzB
      exact hxNotB hzB
    · rw [mem_singleton.mp hz] at hzB
      exact hyNotB hzB
  have hTcard : ((insert x (singleton y) : Finset (Fin 67))).card = 2 := by
    rw [card_insert_of_notMem (by simpa using hxy), card_singleton]
  have hCard : (B ∪ insert x (singleton y)).card = 10 := by
    rw [card_union_of_disjoint hDis, hB8, hTcard]
  have hCap := hInd.card_le_indepNum
  omega

open Classical in
/-- At bare degree eight a vertex has either no non-bare neighbour or exactly two. -/
theorem grade_eight_extra_card
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 9) {u : Fin 67} (hu8 : bareDegree G u = 8) :
    (G.neighborFinset u \ (univ.filter (Bare G u))).card = 0 ∨
      (G.neighborFinset u \ (univ.filter (Bare G u))).card = 2 := by
  classical
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let E := G.neighborFinset u \ B
  change E.card = 0 ∨ E.card = 2
  have hB8 : B.card = 8 := hu8
  have hBsub : B ⊆ G.neighborFinset u := fun x hx =>
    (G.mem_neighborFinset u x).mpr (mem_filter.mp hx).2.1
  have hPart := card_sdiff_add_card_eq_card hBsub
  rw [G.card_neighborFinset_eq_degree, hB8] at hPart
  change E.card + 8 = G.degree u at hPart
  have hDegree : G.degree u ≤ 10 :=
    independence_nine_grade_eight_degree_le_ten hG hAlpha hu8
  have hE2 : E.card ≤ 2 := by omega
  rcases Nat.eq_zero_or_pos E.card with hzero | hpos
  · exact Or.inl hzero
  · right
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    have hAdjx : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_sdiff.mp hx).1
    have hNotBarex : ¬ Bare G u x := fun hb =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, hb⟩)
    have hWit : ∃ w, G.Adj w u ∧ G.Adj w x := by
      by_contra h
      exact hNotBarex ⟨hAdjx, h⟩
    obtain ⟨w, hwu, hwx⟩ := hWit
    have hwN : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr hwu.symm
    have hwNotB : w ∉ B := fun hb =>
      (mem_filter.mp hb).2.2 ⟨x, hAdjx.symm, hwx.symm⟩
    have hwE : w ∈ E := mem_sdiff.mpr ⟨hwN, hwNotB⟩
    have hwx_ne : w ≠ x := fun h => G.irrefl (h ▸ hwx)
    have hSub : ((insert x (singleton w) : Finset (Fin 67))) ⊆ E := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hx
      · rw [mem_singleton.mp hz]
        exact hwE
    have hTwoCard : ((insert x (singleton w) : Finset (Fin 67))).card = 2 := by
      rw [card_insert_of_notMem (by simpa using hwx_ne.symm), card_singleton]
    have hTwo : 2 ≤ E.card := by
      rw [← hTwoCard]
      exact card_le_card hSub
    omega

#print axioms grade_eight_extra_clique
#print axioms grade_eight_extra_card

end Erdos151.Order67.ElevenHighThirteen
