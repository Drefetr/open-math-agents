import Order67ThirteenHighTwelveOneLowerSupportFamily

/-! Three compatible support rows on a three-component partition. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset

open Classical in
theorem support_complement_of_component_opposites
    {V : Type*} [DecidableEq V] {P X Y S : Finset V} {F : Finset (Finset V)}
    (hCover : F.biUnion id = P) (hX : X ⊆ P) (hY : Y ⊆ P)
    (hOpp : ∀ C ∈ F,
      (C ∩ X = C ∩ S ∧ C ∩ Y = C \ S) ∨ (C ∩ Y = C ∩ S ∧ C ∩ X = C \ S)) :
    Disjoint X Y ∧ X ∪ Y = P := by
  have hOne (v : V) (hv : v ∈ P) : (v ∈ X ∨ v ∈ Y) ∧ ¬ (v ∈ X ∧ v ∈ Y) := by
    have h : v ∈ F.biUnion id := hCover.symm ▸ hv
    obtain ⟨C, hC, hvC⟩ := mem_biUnion.mp h
    rcases hOpp C hC with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · have hx := congrArg (fun Z : Finset V => v ∈ Z) hx
      have hy := congrArg (fun Z : Finset V => v ∈ Z) hy
      simp only [mem_inter, mem_sdiff, hvC, true_and] at hx hy
      tauto
    · have hx := congrArg (fun Z : Finset V => v ∈ Z) hx
      have hy := congrArg (fun Z : Finset V => v ∈ Z) hy
      simp only [mem_inter, mem_sdiff, hvC, true_and] at hx hy
      tauto
  exact ⟨disjoint_left.mpr (fun v hx hy => (hOne v (hX hx)).2 ⟨hx, hy⟩),
    subset_antisymm (union_subset hX hY) (fun v hv => mem_union.mpr (hOne v hv).1)⟩

open Classical in
theorem support_family_rebase
    {V : Type*} [DecidableEq V] {S T : Finset V} {F : Finset (Finset V)} {Q : Set (Finset V)}
    (hS : S ∈ Q) (hT : T ∈ Q)
    (hParity : ∀ Y ∈ Q, ∀ C ∈ F, C ∩ Y = C ∩ S ∨ C ∩ Y = C \ S)
    (hFlip : ∀ C ∈ F, ∃ Y ∈ Q, C ∩ Y = C \ S) :
    (∀ Y ∈ Q, ∀ C ∈ F, C ∩ Y = C ∩ T ∨ C ∩ Y = C \ T) ∧
    (∀ C ∈ F, ∃ Y ∈ Q, C ∩ Y = C \ T) := by
  have hStay (C : Finset V) (he : C ∩ T = C ∩ S) : C \ T = C \ S := by
    ext v
    have h := congrArg (fun Z : Finset V => v ∈ Z) he
    simp only [mem_sdiff, mem_inter] at *
    tauto
  have hOther (C : Finset V) (he : C ∩ T = C \ S) : C \ T = C ∩ S := by
    ext v
    have h := congrArg (fun Z : Finset V => v ∈ Z) he
    simp only [mem_sdiff, mem_inter] at *
    tauto
  constructor
  · intro Y hY C hC
    rcases hParity T hT C hC with ht | ht
    · rw [ht, hStay C ht]
      exact hParity Y hY C hC
    · rw [ht, hOther C ht, or_comm]
      exact hParity Y hY C hC
  · intro C hC
    rcases hParity T hT C hC with ht | ht
    · simpa only [hStay C ht] using hFlip C hC
    · exact ⟨S, hS, (hOther C ht).symm⟩

open Classical in
theorem support_family_three_row_pattern
    {V : Type*} [DecidableEq V] {C₀ C₁ C₂ S M : Finset V} {Q : Set (Finset V)}
    (hDis : Disjoint C₀ C₁)
    (hRich : ((C₀ ∩ S) ∩ M).card = 2) (hPositive : 0 < ((C₁ \ S) ∩ M).card)
    (hMark : ∀ Y ∈ Q, (Y ∩ M).card ≤ 2)
    (hParity : ∀ Y ∈ Q, ∀ C ∈ ({C₀, C₁, C₂} : Finset (Finset V)), C ∩ Y = C ∩ S ∨ C ∩ Y = C \ S)
    (hFlip : ∀ C ∈ ({C₀, C₁, C₂} : Finset (Finset V)), ∃ Y ∈ Q, C ∩ Y = C \ S)
    (hNoOpp : ∀ X ∈ Q, ∀ Y ∈ Q, (∀ C ∈ ({C₀, C₁, C₂} : Finset (Finset V)),
      (C ∩ X = C ∩ S ∧ C ∩ Y = C \ S) ∨ (C ∩ Y = C ∩ S ∧ C ∩ X = C \ S)) → False)
    (hS : S ∈ Q) :
    ∃ Y ∈ Q, ∃ Z ∈ Q,
      C₀ ∩ Y = C₀ \ S ∧ C₁ ∩ Y = C₁ \ S ∧ C₂ ∩ Y = C₂ ∩ S ∧
      C₀ ∩ Z = C₀ \ S ∧ C₁ ∩ Z = C₁ ∩ S ∧ C₂ ∩ Z = C₂ \ S := by
  let F : Finset (Finset V) := {C₀, C₁, C₂}
  have h₀ : C₀ ∈ F := by simp [F]
  have h₁ : C₁ ∈ F := by simp [F]
  have h₂ : C₂ ∈ F := by simp [F]
  have hOver {X : Finset V} (hX : X ∈ Q)
      (hX₀ : C₀ ∩ X = C₀ ∩ S) (hX₁ : C₁ ∩ X = C₁ \ S) : False := by
    have hd : Disjoint ((C₀ ∩ X) ∩ M) ((C₁ ∩ X) ∩ M) :=
      hDis.mono (inter_subset_left.trans inter_subset_left) (inter_subset_left.trans inter_subset_left)
    have hs : ((C₀ ∩ X) ∩ M) ∪ ((C₁ ∩ X) ∩ M) ⊆ X ∩ M := by
      intro v hv
      rcases mem_union.mp hv with hv | hv <;>
        exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).2, (mem_inter.mp hv).2⟩
    have hc := (card_le_card hs).trans (hMark X hX)
    rw [card_union_of_disjoint hd, hX₀, hX₁, hRich] at hc
    omega
  have hNoAll {X : Finset V} (hX : X ∈ Q)
      (hX₀ : C₀ ∩ X = C₀ \ S) (hX₁ : C₁ ∩ X = C₁ \ S) (hX₂ : C₂ ∩ X = C₂ \ S) : False := by
    apply hNoOpp S hS X hX
    intro C hC
    simp only [mem_insert, mem_singleton] at hC
    rcases hC with e | e | e
    · exact Or.inl ⟨rfl, e.symm ▸ hX₀⟩
    · exact Or.inl ⟨rfl, e.symm ▸ hX₁⟩
    · exact Or.inl ⟨rfl, e.symm ▸ hX₂⟩
  obtain ⟨Y, hY, hY₁⟩ := hFlip C₁ h₁
  have hY₀ := (hParity Y hY C₀ h₀).resolve_left (fun h => hOver hY h hY₁)
  have hY₂ := (hParity Y hY C₂ h₂).resolve_right (hNoAll hY hY₀ hY₁)
  obtain ⟨Z, hZ, hZ₂⟩ := hFlip C₂ h₂
  have hZ₁ := (hParity Z hZ C₁ h₁).resolve_right fun he =>
    (hParity Z hZ C₀ h₀).elim (fun h => hOver hZ h he) (fun h => hNoAll hZ h he hZ₂)
  have hZ₀ := (hParity Z hZ C₀ h₀).resolve_left (fun he => by
    apply hNoOpp Y hY Z hZ
    intro C hC
    simp only [mem_insert, mem_singleton] at hC
    rcases hC with e | e | e
    · exact Or.inr (e.symm ▸ ⟨he, hY₀⟩)
    · exact Or.inr (e.symm ▸ ⟨hZ₁, hY₁⟩)
    · exact Or.inl (e.symm ▸ ⟨hY₂, hZ₂⟩))
  exact ⟨Y, hY, Z, hZ, hY₀, hY₁, hY₂, hZ₀, hZ₁, hZ₂⟩

theorem four_or_more_contacts_on_three_high_sides
    {a b c x y z : ℕ}
    (h0 : a + x ≤ 2) (h1 : b + y ≤ 2) (h2 : c + z ≤ 2)
    (_hi0 : a = 0 ∨ x = 0) (_hi1 : b = 0 ∨ y = 0) (_hi2 : c = 0 ∨ z = 0)
    (hSum : 4 ≤ a + b + c + x + y + z)
    (hS : a + y + z ≤ 2) (hT : x + b + z ≤ 2) (hU : x + y + c ≤ 2) :
    x + y + z = 0 := by
  omega

theorem five_contacts_on_three_high_sides
    {a b c x y z : ℕ}
    (h0 : a + x ≤ 2) (h1 : b + y ≤ 2) (h2 : c + z ≤ 2)
    (hi0 : a = 0 ∨ x = 0) (hi1 : b = 0 ∨ y = 0) (hi2 : c = 0 ∨ z = 0)
    (hSum : a + b + c + x + y + z = 5)
    (hS : a + y + z ≤ 2) (hT : x + b + z ≤ 2) (hU : x + y + c ≤ 2) :
    x + y + z = 0 :=
  four_or_more_contacts_on_three_high_sides h0 h1 h2 hi0 hi1 hi2 (by omega) hS hT hU

#print axioms support_family_three_row_pattern
#print axioms five_contacts_on_three_high_sides
end Erdos151.Order67.RankTwelveCrossing
