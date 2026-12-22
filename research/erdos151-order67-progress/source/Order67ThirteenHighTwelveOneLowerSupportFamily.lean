import Order67ThirteenHighTwelveNoEightNoTenOneLowerComponents

/-! Component orientations forced by a family of independent high supports. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset

open Classical in
theorem support_family_realizes_opposite_side
    {V : Type*} [DecidableEq V] {P S M : Finset V} {F : Finset (Finset V)} {Q : Set (Finset V)}
    (hCover : F.biUnion id = P) (hSeparate : (F : Set (Finset V)).PairwiseDisjoint id)
    (hP : M ⊆ P) (hM : 3 ≤ M.card) (hS : S ∈ Q)
    (hCount : ∀ Y ∈ Q, (Y ∩ M).card ≤ 2)
    (hHalf : ∀ C ∈ F, 2 ≤ (C ∩ S).card ∧ (C ∩ M).card ≤ (C ∩ S).card)
    (hParity : ∀ Y ∈ Q, ∀ C ∈ F, C ∩ Y = C ∩ S ∨ C ∩ Y = C \ S)
    (hOmit : ∀ x ∈ P \ M, ∃ Y ∈ Q, x ∉ Y) :
    ∀ C ∈ F, ∃ Y ∈ Q, C ∩ Y = C \ S := by
  intro C hC
  by_contra! hNo
  have hStay (Y : Finset V) (hY : Y ∈ Q) : C ∩ Y = C ∩ S :=
    (hParity Y hY C hC).resolve_right (hNo Y hY)
  have hBoth : C ∩ S ⊆ M := by
    intro x hx
    obtain ⟨hxC, hxS⟩ := mem_inter.mp hx
    have hxP : x ∈ P := hCover ▸ mem_biUnion.mpr ⟨C, hC, hxC⟩
    by_contra hxM
    obtain ⟨Y, hY, hxY⟩ := hOmit x (mem_sdiff.mpr ⟨hxP, hxM⟩)
    have hxCY : x ∈ C ∩ Y := (hStay Y hY).symm ▸ hx
    exact hxY (mem_inter.mp hxCY).2
  have hCS : C ∩ S ⊆ S ∩ M := fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2, hBoth hx⟩
  have hCards := hHalf C hC
  have hCS2 : (C ∩ S).card = 2 := by
    have h := card_le_card hCS
    have hs := hCount S hS
    omega
  have hEq : C ∩ S = S ∩ M := eq_of_subset_of_card_le hCS (by
    rw [hCS2]; exact hCount S hS)
  have hNotAll : ¬ M ⊆ C := by
    intro hSub
    have h := card_le_card (show M ⊆ C ∩ M from fun x hx => mem_inter.mpr ⟨hSub hx, hx⟩)
    omega
  obtain ⟨v, hvM, hvC⟩ : ∃ v ∈ M, v ∉ C := by
    by_contra! h
    exact hNotAll (fun _ hv => h _ hv)
  have hvCover : v ∈ F.biUnion id := hCover.symm ▸ hP hvM
  obtain ⟨D, hD, hvD⟩ := mem_biUnion.mp hvCover
  have hCD : C ≠ D := fun he => hvC (he.symm ▸ hvD)
  have hDisj : Disjoint C D := hSeparate hC hD hCD
  have hvS : v ∉ S := fun hvS =>
    hvC (mem_inter.mp (hEq.symm ▸ (mem_inter.mpr ⟨hvS, hvM⟩ : v ∈ S ∩ M))).1
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (D ∩ S).card from
    lt_of_lt_of_le (by decide : 0 < 2) (hHalf D hD).1)
  obtain ⟨hxD, hxS⟩ := mem_inter.mp hx
  have hxP : x ∈ P := hCover ▸ mem_biUnion.mpr ⟨D, hD, hxD⟩
  have hxM : x ∉ M := fun hxM =>
    disjoint_left.mp hDisj (mem_inter.mp (hEq.symm ▸ (mem_inter.mpr ⟨hxS, hxM⟩ : x ∈ S ∩ M))).1 hxD
  obtain ⟨Y, hY, hxY⟩ := hOmit x (mem_sdiff.mpr ⟨hxP, hxM⟩)
  have hFlip : D ∩ Y = D \ S := (hParity Y hY D hD).resolve_left (fun he =>
    hxY (mem_inter.mp (he.symm ▸ hx)).2)
  have hvY : v ∈ Y := (mem_inter.mp (hFlip.symm ▸ mem_sdiff.mpr ⟨hvD, hvS⟩)).2
  have hOver : insert v (C ∩ S) ⊆ Y ∩ M := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact mem_inter.mpr ⟨hvY, hvM⟩
    · have hwY : w ∈ C ∩ Y := (hStay Y hY).symm ▸ hw
      exact mem_inter.mpr ⟨(mem_inter.mp hwY).2, hBoth hw⟩
  have hvCS : v ∉ C ∩ S := fun h => hvC (mem_inter.mp h).1
  have hBad := (card_le_card hOver).trans (hCount Y hY)
  rw [card_insert_of_notMem hvCS, hCS2] at hBad
  omega

#print axioms support_family_realizes_opposite_side

open Classical in
theorem support_family_complementary_of_at_most_two_components
    {V : Type*} [DecidableEq V] {P S : Finset V} {F : Finset (Finset V)} {Q : Set (Finset V)}
    (hCover : F.biUnion id = P) (hPF : 0 < F.card) (hF2 : F.card ≤ 2)
    (hS : S ∈ Q) (hSub : ∀ Y ∈ Q, Y ⊆ P)
    (hParity : ∀ Y ∈ Q, ∀ C ∈ F, C ∩ Y = C ∩ S ∨ C ∩ Y = C \ S)
    (hFlip : ∀ C ∈ F, ∃ Y ∈ Q, C ∩ Y = C \ S) :
    ∃ X ∈ Q, ∃ Y ∈ Q, Disjoint X Y ∧ X ∪ Y = P := by
  have hCombine (X Y : Finset V) (hX : X ∈ Q) (hY : Y ∈ Q)
      (hOpp : ∀ C ∈ F, ∀ v ∈ C, v ∈ X ↔ v ∉ Y) : Disjoint X Y ∧ X ∪ Y = P := by
    have hLocal (v : V) (hv : v ∈ P) : v ∈ X ↔ v ∉ Y := by
      have h : v ∈ F.biUnion id := hCover.symm ▸ hv
      obtain ⟨C, hC, hvC⟩ := mem_biUnion.mp h
      exact hOpp C hC v hvC
    refine ⟨disjoint_left.mpr (fun v hvX hvY => ((hLocal v (hSub X hX hvX)).mp hvX) hvY), ?_⟩
    ext v
    constructor
    · intro hv
      exact (mem_union.mp hv).elim (fun h => hSub X hX h) (fun h => hSub Y hY h)
    · intro hvP
      by_cases hvY : v ∈ Y
      · exact mem_union_right _ hvY
      · exact mem_union_left _ ((hLocal v hvP).mpr hvY)
  have hSides (C X Y : Finset V) (hX : C ∩ X = C ∩ S) (hY : C ∩ Y = C \ S)
      (v : V) (hv : v ∈ C) : v ∈ X ↔ v ∉ Y := by
    constructor
    · intro hvX hvY
      have hVS := (mem_inter.mp (hX ▸ mem_inter.mpr ⟨hv, hvX⟩)).2
      exact (mem_sdiff.mp (hY ▸ mem_inter.mpr ⟨hv, hvY⟩)).2 hVS
    · intro hvY
      by_contra hvX
      have hnS : v ∉ S := fun h => hvX (mem_inter.mp (hX.symm ▸ mem_inter.mpr ⟨hv, h⟩)).2
      exact hvY (mem_inter.mp (hY.symm ▸ mem_sdiff.mpr ⟨hv, hnS⟩)).2
  by_cases hF1 : F.card = 1
  · obtain ⟨C, rfl⟩ := card_eq_one.mp hF1
    obtain ⟨Y, hY, hCY⟩ := hFlip C (mem_singleton_self _)
    refine ⟨S, hS, Y, hY, hCombine S Y hS hY ?_⟩
    intro D hD v hv
    have he := mem_singleton.mp hD
    subst D
    exact hSides C S Y rfl hCY v hv
  · obtain ⟨C, D, hCD, rfl⟩ := card_eq_two.mp (show F.card = 2 by omega)
    have hC : C ∈ ({C, D} : Finset _) := mem_insert_self _ _
    have hD : D ∈ ({C, D} : Finset _) := mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨Y, hY, hCY⟩ := hFlip C hC
    rcases hParity Y hY D hD with hDY | hDY
    · obtain ⟨Z, hZ, hDZ⟩ := hFlip D hD
      rcases hParity Z hZ C hC with hCZ | hCZ
      · refine ⟨Y, hY, Z, hZ, hCombine Y Z hY hZ ?_⟩
        intro E hE v hv
        simp only [mem_insert, mem_singleton] at hE
        rcases hE with hEC | hED
        · rw [hEC] at hv
          have hs := hSides C Z Y hCZ hCY v hv
          tauto
        · rw [hED] at hv
          exact hSides D Y Z hDY hDZ v hv
      · refine ⟨S, hS, Z, hZ, hCombine S Z hS hZ ?_⟩
        intro E hE v hv
        simp only [mem_insert, mem_singleton] at hE
        rcases hE with hEC | hED
        · exact hSides C S Z rfl hCZ v (hEC ▸ hv)
        · exact hSides D S Z rfl hDZ v (hED ▸ hv)
    · refine ⟨S, hS, Y, hY, hCombine S Y hS hY ?_⟩
      intro E hE v hv
      simp only [mem_insert, mem_singleton] at hE
      rcases hE with hEC | hED
      · exact hSides C S Y rfl hCY v (hEC ▸ hv)
      · exact hSides D S Y rfl hDY v (hED ▸ hv)

#print axioms support_family_complementary_of_at_most_two_components
end Erdos151.Order67.RankTwelveCrossing
