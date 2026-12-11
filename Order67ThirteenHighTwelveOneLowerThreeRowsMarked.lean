import Order67ThirteenHighTwelveOneLowerThreeRows

/-! Four marks determine which component sides occur in the three support rows. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset

open Classical in
theorem four_marks_support_rows
    {V : Type*} [DecidableEq V] {P S M : Finset V} {F : Finset (Finset V)} {Q : Set (Finset V)}
    (hCover : F.biUnion id = P) (hSep : (F : Set (Finset V)).PairwiseDisjoint id)
    (hF : F.card = 3) (hMP : M ⊆ P) (hM : 4 ≤ M.card) (hS : S ∈ Q)
    (hCount : ∀ Y ∈ Q, (Y ∩ M).card ≤ 2) (hSub : ∀ Y ∈ Q, Y ⊆ P)
    (hCap : ∀ C ∈ F, (C ∩ M).card ≤ 2)
    (hOneSide : ∀ C ∈ F, C ∩ M ⊆ C ∩ S ∨ C ∩ M ⊆ C \ S)
    (hParity : ∀ Y ∈ Q, ∀ C ∈ F, C ∩ Y = C ∩ S ∨ C ∩ Y = C \ S)
    (hFlip : ∀ C ∈ F, ∃ Y ∈ Q, C ∩ Y = C \ S)
    (hNo : ∀ X ∈ Q, ∀ Y ∈ Q, Disjoint X Y → X ∪ Y = P → False) :
    ∃ C₀ C₁ C₂ : Finset V, C₀ ≠ C₁ ∧ C₀ ≠ C₂ ∧ C₁ ≠ C₂ ∧ F = {C₀, C₁, C₂} ∧
      ∃ T ∈ Q, ∃ Y ∈ Q, ∃ Z ∈ Q,
        M ⊆ (C₀ ∩ T) ∪ (C₁ \ T) ∪ (C₂ \ T) ∧
        C₀ ∩ Y = C₀ \ T ∧ C₁ ∩ Y = C₁ \ T ∧ C₂ ∩ Y = C₂ ∩ T ∧
        C₀ ∩ Z = C₀ \ T ∧ C₁ ∩ Z = C₁ ∩ T ∧ C₂ ∩ Z = C₂ \ T := by
  have hPart : F.biUnion (fun C => C ∩ M) = M := by
    ext v
    constructor
    · intro hv
      obtain ⟨_, _, h⟩ := mem_biUnion.mp hv
      exact (mem_inter.mp h).2
    · intro hv
      have h : v ∈ F.biUnion id := hCover.symm ▸ hMP hv
      obtain ⟨C, hC, hvC⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨C, hC, mem_inter.mpr ⟨hvC, hv⟩⟩
  have hSum := card_biUnion (show (F : Set (Finset V)).PairwiseDisjoint (fun C => C ∩ M) from by
    intro C hC D hD hCD
    exact (hSep hC hD hCD).mono inter_subset_left inter_subset_left)
  rw [hPart] at hSum
  obtain ⟨C₀, h₀, hTwo⟩ : ∃ C ∈ F, (C ∩ M).card = 2 := by
    by_contra! h
    have hUp := sum_le_sum (s := F) (f := fun C => (C ∩ M).card) (g := fun _ => (1 : ℕ))
      (fun C hC => by have hc := hCap C hC; have hn := h C hC; omega)
    rw [sum_const, smul_eq_mul, hF] at hUp
    omega
  obtain ⟨C₁, h₁E, hPos⟩ : ∃ C ∈ F.erase C₀, 0 < (C ∩ M).card := by
    by_contra! h
    have h0 : (∑ C ∈ F.erase C₀, (C ∩ M).card) = 0 := sum_eq_zero fun C hC => Nat.eq_zero_of_le_zero (h C hC)
    have he := sum_erase_add F (fun C => (C ∩ M).card) h₀
    rw [h0, hTwo, ← hSum] at he
    omega
  obtain ⟨h₁₀, h₁⟩ := mem_erase.mp h₁E
  have hER : 0 < ((F.erase C₀).erase C₁).card := by
    rw [card_erase_of_mem h₁E, card_erase_of_mem h₀, hF]
    decide
  obtain ⟨C₂, h₂E⟩ := card_pos.mp hER
  obtain ⟨h₂₁, h₂E⟩ := mem_erase.mp h₂E
  obtain ⟨h₂₀, h₂⟩ := mem_erase.mp h₂E
  have hFE : F = {C₀, C₁, C₂} := by
    symm
    apply eq_of_subset_of_card_le
    · intro D hD
      simp only [mem_insert, mem_singleton] at hD
      rcases hD with h | h | h
      · exact h.symm ▸ h₀
      · exact h.symm ▸ h₁
      · exact h.symm ▸ h₂
    · rw [hF]
      simp [card_insert_of_notMem, h₁₀.symm, h₂₀.symm, h₂₁.symm]
  obtain ⟨T, hT, hTM⟩ : ∃ T ∈ Q, C₀ ∩ M ⊆ C₀ ∩ T := by
    rcases hOneSide C₀ h₀ with h | h
    · exact ⟨S, hS, h⟩
    · obtain ⟨T, hT, he⟩ := hFlip C₀ h₀
      exact ⟨T, hT, he.symm ▸ h⟩
  have hMT : T ∩ M = C₀ ∩ M := by
    symm
    apply eq_of_subset_of_card_le (fun v hv => mem_inter.mpr ⟨(mem_inter.mp (hTM hv)).2, (mem_inter.mp hv).2⟩)
    rw [hTwo]
    exact hCount T hT
  have hRich : ((C₀ ∩ T) ∩ M).card = 2 := by
    have he : (C₀ ∩ T) ∩ M = C₀ ∩ M := by
      ext v
      exact ⟨fun h => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp h).1).1, (mem_inter.mp h).2⟩,
        fun h => mem_inter.mpr ⟨hTM h, (mem_inter.mp h).2⟩⟩
    rw [he, hTwo]
  have hMiss (C : Finset V) (hC : C ∈ F) (hne : C₀ ≠ C) {v : V} (hv : v ∈ C ∩ M) : v ∉ T := by
    intro hvT
    have hv₀ := (mem_inter.mp (hMT ▸ mem_inter.mpr ⟨hvT, (mem_inter.mp hv).2⟩)).1
    exact disjoint_left.mp (hSep h₀ hC hne) hv₀ (mem_inter.mp hv).1
  have hPositive : 0 < ((C₁ \ T) ∩ M).card := by
    apply hPos.trans_le (card_le_card _)
    intro v hv
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hv).1, hMiss C₁ h₁ h₁₀.symm hv⟩, (mem_inter.mp hv).2⟩
  obtain ⟨hParT, hFlipT⟩ := support_family_rebase hS hT hParity hFlip
  rw [hFE] at hParT hFlipT
  have hNoOpp (X : Finset V) (hX : X ∈ Q) (Y : Finset V) (hY : Y ∈ Q)
      (hOpp : ∀ C ∈ ({C₀, C₁, C₂} : Finset (Finset V)),
        (C ∩ X = C ∩ T ∧ C ∩ Y = C \ T) ∨ (C ∩ Y = C ∩ T ∧ C ∩ X = C \ T)) : False := by
    rw [← hFE] at hOpp
    obtain ⟨hD, hU⟩ := support_complement_of_component_opposites hCover (hSub X hX) (hSub Y hY) hOpp
    exact hNo X hX Y hY hD hU
  obtain ⟨Y, hY, Z, hZ, hy₀, hy₁, hy₂, hz₀, hz₁, hz₂⟩ :=
    support_family_three_row_pattern (hSep h₀ h₁ h₁₀.symm) hRich hPositive hCount hParT hFlipT hNoOpp hT
  refine ⟨C₀, C₁, C₂, h₁₀.symm, h₂₀.symm, h₂₁.symm, hFE, T, hT, Y, hY, Z, hZ,
    ?_, hy₀, hy₁, hy₂, hz₀, hz₁, hz₂⟩
  intro v hv
  have hc : v ∈ F.biUnion id := hCover.symm ▸ hMP hv
  obtain ⟨C, hC, hvC⟩ := mem_biUnion.mp hc
  rw [hFE] at hC
  simp only [mem_insert, mem_singleton] at hC
  rcases hC with h | h | h
  · exact mem_union_left _ (mem_union_left _ (hTM (mem_inter.mpr ⟨h ▸ hvC, hv⟩)))
  · have hvc : v ∈ C₁ := h ▸ hvC
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hvc, hMiss C₁ h₁ h₁₀.symm (mem_inter.mpr ⟨hvc, hv⟩)⟩))
  · have hvc : v ∈ C₂ := h ▸ hvC
    exact mem_union_right _ (mem_sdiff.mpr ⟨hvc, hMiss C₂ h₂ h₂₀.symm (mem_inter.mpr ⟨hvc, hv⟩)⟩)

#print axioms four_marks_support_rows
end Erdos151.Order67.RankTwelveCrossing
