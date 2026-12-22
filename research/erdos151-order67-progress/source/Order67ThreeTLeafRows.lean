import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Lean.Elab.Tactic.Omega

/-! The two-row obstruction on the surviving three-`T` geometry. -/

namespace Erdos151.Order67

open Finset

private def threeTHighEdges : Finset (Fin 14 × Fin 14) :=
  {(0, 6), (1, 7), (2, 8), (3, 10), (4, 11), (5, 12),
    (6, 10), (6, 13), (7, 11), (7, 13), (8, 12), (8, 13),
    (9, 10), (9, 11), (9, 13), (10, 12), (11, 12)}

/-- High bare adjacency in the three-`T` geometry with residual degrees
three, four, four, four, and four. -/
abbrev ThreeTHighAdjacent (a b : Fin 14) : Prop :=
  (a, b) ∈ threeTHighEdges ∨ (b, a) ∈ threeTHighEdges

def ThreeTHighIndependent (S : Finset (Fin 14)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ¬ ThreeTHighAdjacent a b

def threeTLeafMarks : Finset (Fin 14) := {0, 1, 2, 3, 4, 5}

def threeTSeventhSupport : Finset (Fin 14) := threeTLeafMarks.erase 4 ∪ {11, 13}

private theorem three_t_excludes_adjacent {S : Finset (Fin 14)} {a b : Fin 14}
    (hInd : ThreeTHighIndependent S) (ha : a ∈ S) (hab : ThreeTHighAdjacent a b) : b ∉ S :=
  fun hb => hInd a ha b hb hab

/-- Vertex 7 keeps the two degree-four mates. Its five-leaf row therefore
chooses every leaf except the one at 11. -/
theorem three_t_seventh_high_row_eq (R : Finset (Fin 14))
    (hInd : ThreeTHighIndependent R) (hKeep : ∀ y, ThreeTHighAdjacent 7 y → y ∈ R)
    (hSize : R.card = 7) (hLeaves : (R ∩ threeTLeafMarks).card = 5) : R = threeTSeventhSupport := by
  have h11 := hKeep 11 (by decide)
  have h13 := hKeep 13 (by decide)
  have hNo4 := three_t_excludes_adjacent hInd h11 (by decide : ThreeTHighAdjacent 11 4)
  have hSub : R ∩ threeTLeafMarks ⊆ threeTLeafMarks.erase 4 := by
    intro a ha
    obtain ⟨haR, haV⟩ := mem_inter.mp ha
    exact mem_erase.mpr ⟨fun e => hNo4 (e ▸ haR), haV⟩
  have hSelected : R ∩ threeTLeafMarks = threeTLeafMarks.erase 4 :=
    eq_of_subset_of_card_le hSub (by rw [hLeaves]; decide)
  have hSup : threeTSeventhSupport ⊆ R := by
    unfold threeTSeventhSupport
    apply union_subset
    · rw [← hSelected]
      exact inter_subset_left
    · simp [insert_subset_iff, h11, h13]
  exact (eq_of_subset_of_card_le hSup (by rw [hSize]; decide)).symm

/-- The width-seven row at leaf 3 cannot retain its degree-four mate and
obey the overlap bound of three into the exact row at 7. -/
theorem three_t_leaf_high_row_contradiction (S : Finset (Fin 14))
    (hInd : ThreeTHighIndependent S) (hThreeOut : 3 ∉ S) (hTenIn : 10 ∈ S)
    (hWidth : S.card = 7) (hLeaves : 3 ≤ (S ∩ threeTLeafMarks).card)
    (h7 : (S ∩ threeTSeventhSupport).card ≤ 3) : False := by
  have h6Out := three_t_excludes_adjacent hInd hTenIn (by decide : ThreeTHighAdjacent 10 6)
  have h9Out := three_t_excludes_adjacent hInd hTenIn (by decide : ThreeTHighAdjacent 10 9)
  have h12Out := three_t_excludes_adjacent hInd hTenIn (by decide : ThreeTHighAdjacent 10 12)
  let commonLeaves := (S ∩ threeTLeafMarks).erase 4
  have hCommon : commonLeaves ⊆ S ∩ threeTSeventhSupport := by
    intro y hy
    obtain ⟨hy4, hySV⟩ := mem_erase.mp hy
    obtain ⟨hyS, hyV⟩ := mem_inter.mp hySV
    exact mem_inter.mpr ⟨hyS, mem_union_left _ (mem_erase.mpr ⟨hy4, hyV⟩)⟩
  have hCommonCap := (card_le_card hCommon).trans h7
  have hLeafCap : (S ∩ threeTLeafMarks).card ≤ 4 := by
    have hErase := pred_card_le_card_erase (s := S ∩ threeTLeafMarks) (a := (4 : Fin 14))
    change (S ∩ threeTLeafMarks).card - 1 ≤ commonLeaves.card at hErase
    omega
  have hNonmarks : S \ threeTLeafMarks ⊆ ({7, 8, 10, 11, 13} : Finset (Fin 14)) := by
    rw [← show ((univ : Finset (Fin 14)) \ threeTLeafMarks) \ {6, 9, 12} = {7, 8, 10, 11, 13}
      by decide]
    intro y hy
    obtain ⟨hyS, hyV⟩ := mem_sdiff.mp hy
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hyV⟩, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact h6Out hyS
    · exact h9Out hyS
    · exact h12Out hyS
  have hCount := card_inter_add_card_sdiff S threeTLeafMarks
  by_cases hFour : (S ∩ threeTLeafMarks).card = 4
  · have hCommonSize : commonLeaves.card = 3 := by
      have hErase := pred_card_le_card_erase (s := S ∩ threeTLeafMarks) (a := (4 : Fin 14))
      change (S ∩ threeTLeafMarks).card - 1 ≤ commonLeaves.card at hErase
      omega
    have hOverlap : commonLeaves = S ∩ threeTSeventhSupport :=
      eq_of_subset_of_card_le hCommon (by omega)
    have hMateOut (y : Fin 14) (hy : y ∈ ({11, 13} : Finset (Fin 14)))
        (hyV : y ∉ threeTLeafMarks) : y ∉ S := by
      intro hyS
      have hyCommon : y ∈ commonLeaves := by
        rw [hOverlap]
        exact mem_inter.mpr ⟨hyS, mem_union_right _ hy⟩
      exact hyV (mem_inter.mp (mem_of_mem_erase hyCommon)).2
    have h11Out := hMateOut 11 (by decide) (by decide)
    have h13Out := hMateOut 13 (by decide) (by decide)
    have hThreeSub : S \ threeTLeafMarks ⊆ ({7, 8, 10} : Finset (Fin 14)) := by
      rw [← show ({7, 8, 10, 11, 13} : Finset (Fin 14)) \ {11, 13} = {7, 8, 10} by decide]
      intro y hy
      refine mem_sdiff.mpr ⟨hNonmarks hy, ?_⟩
      simp only [mem_insert, mem_singleton]
      rintro (rfl | rfl)
      · exact h11Out (mem_sdiff.mp hy).1
      · exact h13Out (mem_sdiff.mp hy).1
    have hThree : S \ threeTLeafMarks = {7, 8, 10} :=
      eq_of_subset_of_card_le hThreeSub (by
        have hSmall : ({7, 8, 10} : Finset (Fin 14)).card = 3 := by decide
        omega)
    have h7In : (7 : Fin 14) ∈ S := by
      have hm : (7 : Fin 14) ∈ S \ threeTLeafMarks := by rw [hThree]; decide
      exact (mem_sdiff.mp hm).1
    have h8In : (8 : Fin 14) ∈ S := by
      have hm : (8 : Fin 14) ∈ S \ threeTLeafMarks := by rw [hThree]; decide
      exact (mem_sdiff.mp hm).1
    have h1Out := three_t_excludes_adjacent hInd h7In (by decide : ThreeTHighAdjacent 7 1)
    have h2Out := three_t_excludes_adjacent hInd h8In (by decide : ThreeTHighAdjacent 8 2)
    have hLeafSub : S ∩ threeTLeafMarks ⊆ ({0, 4, 5} : Finset (Fin 14)) := by
      rw [← show threeTLeafMarks \ {1, 2, 3} = {0, 4, 5} by decide]
      intro y hy
      obtain ⟨hyS, hyV⟩ := mem_inter.mp hy
      refine mem_sdiff.mpr ⟨hyV, ?_⟩
      simp only [mem_insert, mem_singleton]
      rintro (rfl | rfl | rfl)
      · exact h1Out hyS
      · exact h2Out hyS
      · exact hThreeOut hyS
    have hCard := card_le_card hLeafSub
    rw [hFour] at hCard
    exact (by decide : ¬ 4 ≤ ({0, 4, 5} : Finset (Fin 14)).card) hCard
  · have hK : (S ∩ threeTLeafMarks).card = 3 := by omega
    have hFourNonmark : (S \ threeTLeafMarks).card = 4 := by omega
    have h13Out : 13 ∉ S := by
      intro h13In
      have h7Out := three_t_excludes_adjacent hInd h13In (by decide : ThreeTHighAdjacent 13 7)
      have h8Out := three_t_excludes_adjacent hInd h13In (by decide : ThreeTHighAdjacent 13 8)
      have hSub : S \ threeTLeafMarks ⊆ ({10, 11, 13} : Finset (Fin 14)) := by
        rw [← show ({7, 8, 10, 11, 13} : Finset (Fin 14)) \ {7, 8} = {10, 11, 13} by decide]
        intro y hy
        refine mem_sdiff.mpr ⟨hNonmarks hy, ?_⟩
        simp only [mem_insert, mem_singleton]
        rintro (rfl | rfl)
        · exact h7Out (mem_sdiff.mp hy).1
        · exact h8Out (mem_sdiff.mp hy).1
      have hCard := card_le_card hSub
      rw [hFourNonmark] at hCard
      exact (by decide : ¬ 4 ≤ ({10, 11, 13} : Finset (Fin 14)).card) hCard
    have hSub : S \ threeTLeafMarks ⊆ ({7, 8, 10, 11} : Finset (Fin 14)) := by
      rw [← show ({7, 8, 10, 11, 13} : Finset (Fin 14)).erase 13 = {7, 8, 10, 11} by decide]
      intro y hy
      exact mem_erase.mpr ⟨fun e => h13Out (e ▸ (mem_sdiff.mp hy).1), hNonmarks hy⟩
    have hExact : S \ threeTLeafMarks = {7, 8, 10, 11} :=
      eq_of_subset_of_card_le hSub (by rw [hFourNonmark]; decide)
    have h7In : (7 : Fin 14) ∈ S := by
      have hm : (7 : Fin 14) ∈ S \ threeTLeafMarks := by rw [hExact]; decide
      exact (mem_sdiff.mp hm).1
    have h11In : (11 : Fin 14) ∈ S := by
      have hm : (11 : Fin 14) ∈ S \ threeTLeafMarks := by rw [hExact]; decide
      exact (mem_sdiff.mp hm).1
    exact hInd 7 h7In 11 h11In (by decide)

end Erdos151.Order67
