import Order67ThirteenHighTwelveRegularFourMarkSupports

/-! Every low with at least four high contacts is supported on six vertices containing the four marks. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ThirteenHighThirteen (bareContacts_union_disjoint)

open Classical in
theorem regular_four_mark_low_sides
    {G : SimpleGraph (Fin 67)} {P M L : Finset (Fin 67)} {Q : Set (Finset (Fin 67))}
    (hP : P.card = 12) (hReg : ∀ v ∈ P, bareContacts G P v = 2)
    (hMP : M ⊆ P) (hM : M.card = 4) (hMI : ∀ v ∈ M, ∀ w ∈ M, ¬ Bare G v w)
    (hSome : Q.Nonempty)
    (hSub : ∀ S ∈ Q, S ⊆ P) (hI : ∀ S ∈ Q, G.IsIndepSet S) (hWidth : ∀ S ∈ Q, S.card = 6)
    (hCount : ∀ S ∈ Q, (S ∩ M).card ≤ 2) (hOmit : ∀ v ∈ P \ M, ∃ S ∈ Q, v ∉ S)
    (hNo : ∀ X ∈ Q, ∀ Y ∈ Q, Disjoint X Y → X ∪ Y = P → False)
    (hContact : ∀ S ∈ Q, ∀ l ∈ L, bareContacts G S l ≤ 2) :
    ∃ U ⊆ P, U.card = 6 ∧ M ⊆ U ∧ ∀ l ∈ L, 4 ≤ bareContacts G P l → bareContacts G P l = bareContacts G U l := by
  obtain ⟨C₀, C₁, C₂, hUnion, hd₀₁, hd₀₂, hd₁₂, hShape,
    T, hT, Y, hY, Z, hZ, hMU, hy₀, hy₁, hy₂, hz₀, hz₁, hz₂⟩ :=
    regular_four_mark_supports hP hReg hMP hM.ge hMI hSome hSub hI hWidth hCount hOmit hNo
  let F : Finset (Finset (Fin 67)) := {C₀,C₁,C₂}
  have h₀ : C₀ ∈ F := by simp [F]
  have h₁ : C₁ ∈ F := by simp [F]
  have h₂ : C₂ ∈ F := by simp [F]
  have hc₀ : C₀ ⊆ P := fun x hx => hUnion ▸ mem_union_left _ (mem_union_left _ hx)
  have hc₁ : C₁ ⊆ P := fun x hx => hUnion ▸ mem_union_left _ (mem_union_right _ hx)
  have hc₂ : C₂ ⊆ P := fun x hx => hUnion ▸ mem_union_right _ hx
  let U := (C₀ ∩ T) ∪ (C₁ \ T) ∪ (C₂ \ T)
  have hUP : U ⊆ P := union_subset (union_subset (inter_subset_left.trans hc₀) (sdiff_subset.trans hc₁)) (sdiff_subset.trans hc₂)
  have hU₁ : Disjoint (C₀ ∩ T) (C₁ \ T) := hd₀₁.mono inter_subset_left sdiff_subset
  have hU₂ : Disjoint ((C₀ ∩ T) ∪ (C₁ \ T)) (C₂ \ T) :=
    (disjoint_union_left.mpr ⟨hd₀₂, hd₁₂⟩).mono (union_subset_union inter_subset_left sdiff_subset) sdiff_subset
  have hSideCard (C : Finset (Fin 67)) (hC : C ∈ F) (hCP : C ⊆ P) : (C ∩ T).card = 2 ∧ (C \ T).card = 2 := by
    obtain ⟨hC4, hClosed⟩ := hShape C hC
    have he := regular_closed_support_balance hP hReg (hSub T hT) (hI T hT) (hWidth T hT) hCP hClosed
    have hc := card_sdiff_add_card_inter C T
    omega
  have hU6 : U.card = 6 := by
    change ((C₀ ∩ T) ∪ (C₁ \ T) ∪ (C₂ \ T)).card = 6
    rw [card_union_of_disjoint hU₂, card_union_of_disjoint hU₁, (hSideCard C₀ h₀ hc₀).1,
      (hSideCard C₁ h₁ hc₁).2, (hSideCard C₂ h₂ hc₂).2]
  refine ⟨U, hUP, hU6, hMU, ?_⟩
  intro l hl hd
  have hSide (C : Finset (Fin 67)) (hC : C ∈ F) (hCP : C ⊆ P) :=
    four_component_low_contact_sides hP hReg (hSub T hT) (hI T hT) (hWidth T hT)
      hCP (hShape C hC).2 (hShape C hC).1 l
  have hp := bareContacts_on_three_component_parts (G := G) (l := l) hUnion Subset.rfl hd₀₁ hd₀₂ hd₁₂
  rw [inter_eq_left.mpr hc₀, inter_eq_left.mpr hc₁, inter_eq_left.mpr hc₂] at hp
  have ht := bareContacts_on_three_component_parts (G := G) (l := l) hUnion (hSub T hT) hd₀₁ hd₀₂ hd₁₂
  have hy := bareContacts_on_three_component_parts (G := G) (l := l) hUnion (hSub Y hY) hd₀₁ hd₀₂ hd₁₂
  have hz := bareContacts_on_three_component_parts (G := G) (l := l) hUnion (hSub Z hZ) hd₀₁ hd₀₂ hd₁₂
  rw [hy₀, hy₁, hy₂] at hy
  rw [hz₀, hz₁, hz₂] at hz
  have hSplit (C : Finset (Fin 67)) : bareContacts G C l = bareContacts G (C ∩ T) l + bareContacts G (C \ T) l := by
    have hd : Disjoint (C ∩ T) (C \ T) := disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
    have he : (C ∩ T) ∪ (C \ T) = C := by ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have h := bareContacts_union_disjoint (G := G) hd l
    rwa [he] at h
  rw [hSplit C₀, hSplit C₁, hSplit C₂] at hp
  have hTCols := hContact T hT l hl
  have hYCols := hContact Y hY l hl
  have hZCols := hContact Z hZ l hl
  obtain ⟨hi0, hc0⟩ := hSide C₀ h₀ hc₀
  obtain ⟨hi1, hc1⟩ := hSide C₁ h₁ hc₁
  obtain ⟨hi2, hc2⟩ := hSide C₂ h₂ hc₂
  have hNone := four_or_more_contacts_on_three_high_sides
    (b := bareContacts G (C₁ \ T) l) (y := bareContacts G (C₁ ∩ T) l)
    (c := bareContacts G (C₂ \ T) l) (z := bareContacts G (C₂ ∩ T) l)
    hc0 (by omega) (by omega) hi0 (hi1.elim Or.inr Or.inl) (hi2.elim Or.inr Or.inl)
    (by omega) (by omega) (by omega) (by omega)
  change bareContacts G P l = bareContacts G ((C₀ ∩ T) ∪ (C₁ \ T) ∪ (C₂ \ T)) l
  rw [bareContacts_union_disjoint hU₂, bareContacts_union_disjoint hU₁]
  omega

#print axioms regular_four_mark_low_sides
end Erdos151.Order67.RankTwelveCrossing
