import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Lean.Elab.Tactic.Omega

/-! The eight-nonmark theta graph, with paths of lengths one, three, and five. -/

namespace Erdos151.Order67

open Finset

private def thetaEdgePairs : Finset (Fin 14 × Fin 14) :=
  {(0, 6), (1, 7), (2, 8), (3, 9), (4, 10), (5, 11),
    (6, 7), (6, 8), (7, 9), (8, 12), (9, 13), (10, 11), (10, 12), (11, 13), (12, 13)}

/-- The high bare adjacency relation of the theta graph and its six leaves. -/
abbrev ThetaHighAdjacent (a b : Fin 14) : Prop :=
  (a, b) ∈ thetaEdgePairs ∨ (b, a) ∈ thetaEdgePairs

def ThetaHighIndependent (R : Finset (Fin 14)) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, ¬ ThetaHighAdjacent a b

def thetaLeafMarks : Finset (Fin 14) := {0, 1, 2, 3, 4, 5}

def thetaLeftSupport : Finset (Fin 14) := {8, 10, 13} ∪ {0, 1, 3, 5}

def thetaRightSupport : Finset (Fin 14) := {9, 11, 12} ∪ {0, 1, 2, 4}

private theorem theta_excludes_adjacent {R : Finset (Fin 14)} {a b : Fin 14}
    (hInd : ThetaHighIndependent R) (ha : a ∈ R) (hab : ThetaHighAdjacent a b) : b ∉ R :=
  fun hb => hInd a ha b hb hab

private theorem theta_endpoint_support {R N E : Finset (Fin 14)}
    (hSize : R.card = 7) (hLeaves : (R ∩ thetaLeafMarks).card = 4)
    (hN : N ⊆ R) (hNSize : N.card = 3) (hNNoLeaf : Disjoint N thetaLeafMarks)
    (hE : R ∩ thetaLeafMarks ⊆ E) (hESize : E.card = 4) : R = N ∪ E := by
  have hNSub : N ⊆ R \ thetaLeafMarks :=
    fun _ hn => mem_sdiff.mpr ⟨hN hn, fun hl => disjoint_left.mp hNNoLeaf hn hl⟩
  have hNBound := card_inter_add_card_sdiff R thetaLeafMarks
  have hHighEq : N = R \ thetaLeafMarks := eq_of_subset_of_card_le hNSub (by omega)
  have hLeafEq : R ∩ thetaLeafMarks = E := eq_of_subset_of_card_le hE (by omega)
  have hSplit := union_sdiff_of_subset (inter_subset_left : R ∩ thetaLeafMarks ⊆ R)
  rw [sdiff_inter_self_left, hLeafEq, ← hHighEq, union_comm] at hSplit
  exact hSplit.symm

/-- The first degree-three endpoint keeps all three of its old highs. These
exclude two leaves and force its entire support. -/
theorem theta_left_high_row_eq (R : Finset (Fin 14))
    (hInd : ThetaHighIndependent R) (hKeep : ∀ y, ThetaHighAdjacent 12 y → y ∈ R)
    (hSize : R.card = 7) (hLeaves : (R ∩ thetaLeafMarks).card = 4) : R = thetaLeftSupport := by
  have hEight := hKeep 8 (by decide)
  have hTen := hKeep 10 (by decide)
  have hThirteen := hKeep 13 (by decide)
  have hNoTwo := theta_excludes_adjacent hInd hEight (by decide : ThetaHighAdjacent 8 2)
  have hNoFour := theta_excludes_adjacent hInd hTen (by decide : ThetaHighAdjacent 10 4)
  apply theta_endpoint_support hSize hLeaves (N := {8, 10, 13}) (E := {0, 1, 3, 5})
  · simp [insert_subset_iff, hEight, hTen, hThirteen]
  · decide
  · decide
  · rw [← show thetaLeafMarks \ ({2, 4} : Finset (Fin 14)) = {0, 1, 3, 5} by decide]
    intro y hy
    obtain ⟨hyR, hyM⟩ := mem_inter.mp hy
    refine mem_sdiff.mpr ⟨hyM, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl)
    · exact hNoTwo hyR
    · exact hNoFour hyR
  · decide

/-- The other degree-three endpoint has the same forcing pattern. -/
theorem theta_right_high_row_eq (R : Finset (Fin 14))
    (hInd : ThetaHighIndependent R) (hKeep : ∀ y, ThetaHighAdjacent 13 y → y ∈ R)
    (hSize : R.card = 7) (hLeaves : (R ∩ thetaLeafMarks).card = 4) : R = thetaRightSupport := by
  have hNine := hKeep 9 (by decide)
  have hEleven := hKeep 11 (by decide)
  have hTwelve := hKeep 12 (by decide)
  have hNoThree := theta_excludes_adjacent hInd hNine (by decide : ThetaHighAdjacent 9 3)
  have hNoFive := theta_excludes_adjacent hInd hEleven (by decide : ThetaHighAdjacent 11 5)
  apply theta_endpoint_support hSize hLeaves (N := {9, 11, 12}) (E := {0, 1, 2, 4})
  · simp [insert_subset_iff, hNine, hEleven, hTwelve]
  · decide
  · decide
  · rw [← show thetaLeafMarks \ ({3, 5} : Finset (Fin 14)) = {0, 1, 2, 4} by decide]
    intro y hy
    obtain ⟨hyR, hyM⟩ := mem_inter.mp hy
    refine mem_sdiff.mpr ⟨hyM, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl)
    · exact hNoThree hyR
    · exact hNoFive hyR
  · decide

private theorem theta_pair_cap {R : Finset (Fin 14)} {a b : Fin 14}
    (hInd : ThetaHighIndependent R) (hEdge : ThetaHighAdjacent a b) : (R ∩ {a, b}).card ≤ 1 := by
  by_cases ha : a ∈ R
  · have hb := theta_excludes_adjacent hInd ha hEdge
    have hSub : R ∩ {a, b} ⊆ {a} := by
      intro y hy
      obtain ⟨hyR, hyPair⟩ := mem_inter.mp hy
      simp only [mem_insert, mem_singleton] at hyPair
      rcases hyPair with rfl | rfl
      · exact mem_singleton_self _
      · exact (hb hyR).elim
    simpa only [card_singleton] using card_le_card hSub
  · have hSub : R ∩ {a, b} ⊆ {b} := by
      intro y hy
      obtain ⟨hyR, hyPair⟩ := mem_inter.mp hy
      simp only [mem_insert, mem_singleton] at hyPair
      rcases hyPair with rfl | rfl
      · exact (ha hyR).elim
      · exact mem_singleton_self _
    simpa only [card_singleton] using card_le_card hSub

private theorem theta_card_le_six {R : Finset (Fin 14)} (hInd : ThetaHighIndependent R)
    (h0 : 0 ∉ R) (h1 : 1 ∉ R) (h7 : 7 ∉ R) (h8 : 8 ∉ R) : R.card ≤ 6 := by
  let A : Finset (Fin 14) := {2, 6}
  let B : Finset (Fin 14) := {3, 9}
  let C : Finset (Fin 14) := {4, 10}
  let D : Finset (Fin 14) := {5, 11}
  let E : Finset (Fin 14) := {12, 13}
  have hSub : R ⊆ A ∪ B ∪ C ∪ D ∪ E := by
    rw [show A ∪ B ∪ C ∪ D ∪ E = univ \ {0, 1, 7, 8} by decide]
    intro y hy
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl | rfl)
    · exact h0 hy
    · exact h1 hy
    · exact h7 hy
    · exact h8 hy
  have hCovered : R = (R ∩ A) ∪ (R ∩ B) ∪ (R ∩ C) ∪ (R ∩ D) ∪ (R ∩ E) := by
    rw [← inter_union_distrib_left, ← inter_union_distrib_left, ← inter_union_distrib_left,
      ← inter_union_distrib_left, inter_eq_left.mpr hSub]
  have hA : (R ∩ A).card ≤ 2 := by
    exact (card_le_card inter_subset_right).trans (by decide : A.card ≤ 2)
  have hB : (R ∩ B).card ≤ 1 := theta_pair_cap hInd (by decide : ThetaHighAdjacent 3 9)
  have hC : (R ∩ C).card ≤ 1 := theta_pair_cap hInd (by decide : ThetaHighAdjacent 4 10)
  have hD : (R ∩ D).card ≤ 1 := theta_pair_cap hInd (by decide : ThetaHighAdjacent 5 11)
  have hE : (R ∩ E).card ≤ 1 := theta_pair_cap hInd (by decide : ThetaHighAdjacent 12 13)
  have hAB := card_union_le (R ∩ A) (R ∩ B)
  have hABC := card_union_le ((R ∩ A) ∪ (R ∩ B)) (R ∩ C)
  have hABCD := card_union_le ((R ∩ A) ∪ (R ∩ B) ∪ (R ∩ C)) (R ∩ D)
  have hABCDE := card_union_le ((R ∩ A) ∪ (R ∩ B) ∪ (R ∩ C) ∪ (R ∩ D)) (R ∩ E)
  rw [← hCovered] at hABCDE
  omega

private theorem theta_four_nonmarks_force_xi_support {R : Finset (Fin 14)}
    (hInd : ThetaHighIndependent R) (h7 : 7 ∉ R) (h8 : 8 ∉ R)
    (hCount : (R \ thetaLeafMarks).card = 4) : R \ thetaLeafMarks = {6, 9, 11, 12} := by
  have hNo13 : 13 ∉ R := by
    intro h13
    have hNo9 := theta_excludes_adjacent hInd h13 (by decide : ThetaHighAdjacent 13 9)
    have hNo11 := theta_excludes_adjacent hInd h13 (by decide : ThetaHighAdjacent 13 11)
    have hNo12 := theta_excludes_adjacent hInd h13 (by decide : ThetaHighAdjacent 13 12)
    have hSub : R \ thetaLeafMarks ⊆ ({6, 10, 13} : Finset (Fin 14)) := by
      rw [← show (univ \ thetaLeafMarks) \ ({7, 8, 9, 11, 12} : Finset (Fin 14)) = {6, 10, 13}
        by decide]
      intro z hz
      obtain ⟨hzR, hzM⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hzM⟩, ?_⟩
      simp only [mem_insert, mem_singleton]
      rintro (rfl | rfl | rfl | rfl | rfl)
      · exact h7 hzR
      · exact h8 hzR
      · exact hNo9 hzR
      · exact hNo11 hzR
      · exact hNo12 hzR
    have hCard := card_le_card hSub
    rw [hCount] at hCard
    exact (by decide : ¬ 4 ≤ ({6, 10, 13} : Finset (Fin 14)).card) hCard
  have hNo10 : 10 ∉ R := by
    intro h10
    have hNo11 := theta_excludes_adjacent hInd h10 (by decide : ThetaHighAdjacent 10 11)
    have hNo12 := theta_excludes_adjacent hInd h10 (by decide : ThetaHighAdjacent 10 12)
    have hSub : R \ thetaLeafMarks ⊆ ({6, 9, 10} : Finset (Fin 14)) := by
      rw [← show (univ \ thetaLeafMarks) \ ({7, 8, 11, 12, 13} : Finset (Fin 14)) = {6, 9, 10}
        by decide]
      intro z hz
      obtain ⟨hzR, hzM⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hzM⟩, ?_⟩
      simp only [mem_insert, mem_singleton]
      rintro (rfl | rfl | rfl | rfl | rfl)
      · exact h7 hzR
      · exact h8 hzR
      · exact hNo11 hzR
      · exact hNo12 hzR
      · exact hNo13 hzR
    have hCard := card_le_card hSub
    rw [hCount] at hCard
    exact (by decide : ¬ 4 ≤ ({6, 9, 10} : Finset (Fin 14)).card) hCard
  refine eq_of_subset_of_card_le ?_ (by rw [hCount]; decide)
  rw [← show (univ \ thetaLeafMarks) \ ({7, 8, 10, 13} : Finset (Fin 14)) = {6, 9, 11, 12}
    by decide]
  intro z hz
  obtain ⟨hzR, hzM⟩ := mem_sdiff.mp hz
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hzM⟩, ?_⟩
  simp only [mem_insert, mem_singleton]
  rintro (rfl | rfl | rfl | rfl)
  · exact h7 hzR
  · exact h8 hzR
  · exact hNo10 hzR
  · exact hNo13 hzR

/-- The two endpoint receivers rule out either rank at the first leaf.
Their supports cover all vertices except 6 and 7, and share leaf 1. -/
theorem theta_leaf_high_row_contradiction (R : Finset (Fin 14)) (moves : Nat)
    (hInd : ThetaHighIndependent R) (h0 : 0 ∉ R) (h6 : 6 ∈ R)
    (hRank : (moves = 2 ∧ R.card = 5 ∧ (R \ thetaLeafMarks).card = 4) ∨
      (moves = 3 ∧ R.card = 7))
    (hLeft : (R ∩ thetaLeftSupport).card ≤ moves)
    (hRight : (R ∩ thetaRightSupport).card ≤ moves) : False := by
  have h7 := theta_excludes_adjacent hInd h6 (by decide : ThetaHighAdjacent 6 7)
  have h8 := theta_excludes_adjacent hInd h6 (by decide : ThetaHighAdjacent 6 8)
  rcases hRank with ⟨hm, _, hFour⟩ | ⟨hm, hSeven⟩
  · have hHigh := theta_four_nonmarks_force_xi_support hInd h7 h8 hFour
    have hShared : ({9, 11, 12} : Finset (Fin 14)) ⊆ R ∩ thetaRightSupport := by
      intro y hy
      refine mem_inter.mpr ⟨?_, ?_⟩
      · have hyHigh : y ∈ R \ thetaLeafMarks := by
          rw [hHigh]
          exact (by decide : ({9, 11, 12} : Finset (Fin 14)) ⊆ {6, 9, 11, 12}) hy
        exact (mem_sdiff.mp hyHigh).1
      · exact (by decide : ({9, 11, 12} : Finset (Fin 14)) ⊆ thetaRightSupport) hy
    have hCount := (card_le_card hShared).trans hRight
    rw [hm] at hCount
    exact (by decide : ¬ ({9, 11, 12} : Finset (Fin 14)).card ≤ 2) hCount
  · have hCover : R.erase 6 ⊆ (R ∩ thetaLeftSupport) ∪ (R ∩ thetaRightSupport) := by
      rw [← inter_union_distrib_left,
        show thetaLeftSupport ∪ thetaRightSupport = univ \ {6, 7} by decide]
      intro y hy
      obtain ⟨hne, hyR⟩ := mem_erase.mp hy
      refine mem_inter.mpr ⟨hyR, mem_sdiff.mpr ⟨mem_univ _, ?_⟩⟩
      simp only [mem_insert, mem_singleton]
      rintro (rfl | rfl)
      · exact hne rfl
      · exact h7 hyR
    have hUnion := card_le_card hCover
    rw [card_erase_of_mem h6, hSeven] at hUnion
    have hSum := card_union_add_card_inter (R ∩ thetaLeftSupport) (R ∩ thetaRightSupport)
    have h1 : 1 ∉ R := by
      intro hOne
      have hBoth : (1 : Fin 14) ∈ (R ∩ thetaLeftSupport) ∩ (R ∩ thetaRightSupport) :=
        mem_inter.mpr ⟨mem_inter.mpr ⟨hOne, by decide⟩, mem_inter.mpr ⟨hOne, by decide⟩⟩
      have hNonempty := card_pos.mpr ⟨1, hBoth⟩
      omega
    have hBound := theta_card_le_six hInd h0 h1 h7 h8
    omega

end Erdos151.Order67
