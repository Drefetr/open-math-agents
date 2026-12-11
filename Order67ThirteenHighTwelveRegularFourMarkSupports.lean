import Order67ThirteenHighTwelveOneLowerThreeRowsMarked
import Order67ThirteenHighTwelveNoEightNoTenOneLowerFourCycleContacts

/-! Regular high supports with four marks and no complements determine three four-cycles and three support rows. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph

open Classical in
theorem regular_four_mark_supports
    {G : SimpleGraph (Fin 67)} {P M : Finset (Fin 67)} {Q : Set (Finset (Fin 67))}
    (hP : P.card = 12) (hReg : ∀ v ∈ P, bareContacts G P v = 2)
    (hMP : M ⊆ P) (hM : 4 ≤ M.card) (hMI : ∀ v ∈ M, ∀ w ∈ M, ¬ Bare G v w)
    (hSome : Q.Nonempty)
    (hSub : ∀ S ∈ Q, S ⊆ P) (hI : ∀ S ∈ Q, G.IsIndepSet S) (hWidth : ∀ S ∈ Q, S.card = 6)
    (hCount : ∀ S ∈ Q, (S ∩ M).card ≤ 2) (hOmit : ∀ v ∈ P \ M, ∃ S ∈ Q, v ∉ S)
    (hNo : ∀ X ∈ Q, ∀ Y ∈ Q, Disjoint X Y → X ∪ Y = P → False) :
    ∃ C₀ C₁ C₂ : Finset (Fin 67),
      C₀ ∪ C₁ ∪ C₂ = P ∧ Disjoint C₀ C₁ ∧ Disjoint C₀ C₂ ∧ Disjoint C₁ C₂ ∧
      (∀ C ∈ ({C₀,C₁,C₂} : Finset _), C.card = 4 ∧ ∀ v ∈ C, ∀ w ∈ P, Bare G v w → w ∈ C) ∧
      ∃ T ∈ Q, ∃ Y ∈ Q, ∃ Z ∈ Q,
        M ⊆ (C₀ ∩ T) ∪ (C₁ \ T) ∪ (C₂ \ T) ∧
        C₀ ∩ Y = C₀ \ T ∧ C₁ ∩ Y = C₁ \ T ∧ C₂ ∩ Y = C₂ ∩ T ∧
        C₀ ∩ Z = C₀ \ T ∧ C₁ ∩ Z = C₁ ∩ T ∧ C₂ ∩ Z = C₂ \ T := by
  let F := P.attach.image (bareComponent G P)
  obtain ⟨hCover, hSep⟩ := bareComponents_partition (G := G) (P := P)
  change F.biUnion id = P at hCover
  change (F : Set (Finset (Fin 67))).PairwiseDisjoint id at hSep
  obtain ⟨S, hS⟩ := hSome
  obtain ⟨hF, hSum, hSizes⟩ := regular_support_component_count hP hReg (hSub S hS) (hI S hS) (hWidth S hS)
  change F.card ≤ 3 at hF
  change (∑ C ∈ F, (C ∩ S).card) = 6 at hSum
  change ∀ C ∈ F, 2 ≤ (C ∩ S).card ∧ C.card = 2 * (C ∩ S).card at hSizes
  have hCP (C : Finset (Fin 67)) (hC : C ∈ F) : C ⊆ P := by
    obtain ⟨a, _, rfl⟩ := mem_image.mp hC
    exact filter_subset _ _
  have hClosed (C : Finset (Fin 67)) (hC : C ∈ F) : ∀ v ∈ C, ∀ w ∈ P, Bare G v w → w ∈ C := by
    obtain ⟨a, _, rfl⟩ := mem_image.mp hC
    exact fun _ hv _ hw h => bareComponent_closed hv hw h
  have hParity (Y : Finset (Fin 67)) (hY : Y ∈ Q) (C : Finset (Fin 67)) (hC : C ∈ F) :
      C ∩ Y = C ∩ S ∨ C ∩ Y = C \ S := by
    obtain ⟨a, _, rfl⟩ := mem_image.mp hC
    exact regular_support_component_sides hP hReg (hSub Y hY) (hSub S hS) (hWidth Y hY) (hWidth S hS)
      (hI Y hY) (hI S hS) a
  have hHalf (C : Finset (Fin 67)) (hC : C ∈ F) :
      2 ≤ (C ∩ S).card ∧ (C ∩ M).card ≤ (C ∩ S).card := by
    obtain ⟨hLo, hEq⟩ := hSizes C hC
    have hc := regular_closed_bare_independent_cap hReg (hCP C hC) (hClosed C hC) hMI
    exact ⟨hLo, by omega⟩
  have hFlip := support_family_realizes_opposite_side hCover hSep hMP (by omega : 3 ≤ M.card)
    hS hCount hHalf hParity hOmit
  have hFPositive : 0 < F.card := by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < P.card from by omega)
    obtain ⟨C, hC, hxC⟩ := mem_biUnion.mp (hCover.symm ▸ hx)
    exact card_pos.mpr ⟨C, hC⟩
  have hF3 : F.card = 3 := by
    by_contra h
    obtain ⟨X, hX, Y, hY, hd, he⟩ := support_family_complementary_of_at_most_two_components
      hCover hFPositive (by omega : F.card ≤ 2) hS hSub hParity hFlip
    exact hNo X hX Y hY hd he
  have hF4 (C : Finset (Fin 67)) (hC : C ∈ F) : C.card = 4 := by
    have hRest := sum_le_sum (s := F.erase C) (f := fun _ => (2 : ℕ)) (g := fun D => (D ∩ S).card)
      (fun D hD => (hSizes D (mem_of_mem_erase hD)).1)
    rw [sum_const, smul_eq_mul, card_erase_of_mem hC, hF3] at hRest
    have hSplit := sum_erase_add F (fun D => (D ∩ S).card) hC
    obtain ⟨hLo, hEq⟩ := hSizes C hC
    omega
  have hCap (C : Finset (Fin 67)) (hC : C ∈ F) : (C ∩ M).card ≤ 2 := by
    have hc := regular_closed_bare_independent_cap hReg (hCP C hC) (hClosed C hC) hMI
    have h4 := hF4 C hC
    omega
  have hOne (C : Finset (Fin 67)) (hC : C ∈ F) : C ∩ M ⊆ C ∩ S ∨ C ∩ M ⊆ C \ S := by
    by_cases hx : ∃ x ∈ C ∩ M, x ∈ S
    · obtain ⟨x, hxCM, hxS⟩ := hx
      left
      intro y hy
      refine mem_inter.mpr ⟨(mem_inter.mp hy).1, ?_⟩
      by_contra hyS
      have hr := regular_four_component_row hP hReg (hSub S hS) (hI S hS) (hWidth S hS)
        (hCP C hC) (hClosed C hC) (hF4 C hC) (mem_inter.mp hxCM).1
      rw [if_pos hxS] at hr
      have h : y ∈ P.filter (Bare G x) := hr.symm ▸ mem_sdiff.mpr ⟨(mem_inter.mp hy).1, hyS⟩
      exact hMI x (mem_inter.mp hxCM).2 y (mem_inter.mp hy).2 (mem_filter.mp h).2
    · right
      exact fun y hy => mem_sdiff.mpr ⟨(mem_inter.mp hy).1, fun hyS => hx ⟨y, hy, hyS⟩⟩
  obtain ⟨C₀, C₁, C₂, h₀₁, h₀₂, h₁₂, hFE, T, hT, Y, hY, Z, hZ, hMU, hy₀, hy₁, hy₂, hz₀, hz₁, hz₂⟩ :=
    four_marks_support_rows hCover hSep hF3 hMP hM hS hCount hSub hCap hOne hParity hFlip hNo
  have h₀ : C₀ ∈ F := by simp [hFE]
  have h₁ : C₁ ∈ F := by simp [hFE]
  have h₂ : C₂ ∈ F := by simp [hFE]
  have hUnion : C₀ ∪ C₁ ∪ C₂ = P := by
    rw [← hCover, hFE]
    simp [biUnion_insert, union_assoc]
  refine ⟨C₀, C₁, C₂, hUnion, hSep h₀ h₁ h₀₁, hSep h₀ h₂ h₀₂, hSep h₁ h₂ h₁₂,
    ?_, T, hT, Y, hY, Z, hZ, hMU, hy₀, hy₁, hy₂, hz₀, hz₁, hz₂⟩
  intro C hC
  rw [← hFE] at hC
  exact ⟨hF4 C hC, hClosed C hC⟩

#print axioms regular_four_mark_supports
end Erdos151.Order67.RankTwelveCrossing
