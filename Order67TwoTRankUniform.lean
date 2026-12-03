import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

/-! Finite-set consequences of the k4/k5 row-overlap bounds. -/

namespace Erdos151.Order67
open Finset Classical

private theorem leaf_intersection_lower_bound
    {α : Type} [DecidableEq α] (V A B : Finset α)
    (hAV : A ⊆ V) (hBV : B ⊆ V) (hV : V.card = 6)
    (hA : A.card = 4) (hB : B.card = 4) : 2 ≤ (A ∩ B).card := by
  have hUnion : (A ∪ B).card ≤ 6 := by
    calc
      _ ≤ V.card := card_le_card (union_subset hAV hBV)
      _ = 6 := hV
  have hCount := card_union_add_card_inter A B
  omega

private theorem leaf_intersection_4_5_lower_bound
    {α : Type} [DecidableEq α] (V A B : Finset α)
    (hAV : A ⊆ V) (hBV : B ⊆ V) (hV : V.card = 6)
    (hA : A.card = 4) (hB : B.card = 5) : 3 ≤ (A ∩ B).card := by
  have hUnion : (A ∪ B).card ≤ 6 := by
    calc
      _ ≤ V.card := card_le_card (union_subset hAV hBV)
      _ = 6 := hV
  have hCount := card_union_add_card_inter A B
  omega

/-- A width-four row and a width-five row choosing leaves from the same
six-leaf set have at least three common leaves. Thus a directed overlap cap
of two excludes the mixed ranks, regardless of their nonmark choices. -/
theorem two_t_mixed_k4_k5_overlap_impossible
    {α : Type} [DecidableEq α] (V A B X Y S R : Finset α)
    (hV : V.card = 6) (hA : A.card = 4) (hB : B.card = 5)
    (hAV : A ⊆ V) (hBV : B ⊆ V)
    (hS : S = A ∪ X) (hR : R = B ∪ Y)
    (hOverlap : (S ∩ R).card ≤ 2) : False := by
  have hLeaf := leaf_intersection_4_5_lower_bound V A B hAV hBV hV hA hB
  have hSub : A ∩ B ⊆ S ∩ R := by
    intro x hx
    rcases mem_inter.mp hx with ⟨hxA, hxB⟩
    rw [hS, hR]
    exact mem_inter.mpr ⟨mem_union_left _ hxA, mem_union_left _ hxB⟩
  have hLe := card_le_card hSub
  omega

/-- For two k4 rows, the overlap cap forces exactly two common leaves and
disjoint nonmark choices. In particular, if each row has a selected D and R,
those respective choices must differ. -/
theorem two_t_two_k4_nonmark_choices_disjoint
    {α : Type} [DecidableEq α] (V A B X Y S R : Finset α)
    (d₁ d₂ r₁ r₂ : α)
    (hV : V.card = 6) (hA : A.card = 4) (hB : B.card = 4)
    (hAV : A ⊆ V) (hBV : B ⊆ V)
    (hXV : Disjoint V X) (hYV : Disjoint V Y)
    (hS : S = A ∪ X) (hR : R = B ∪ Y)
    (hOverlap : (S ∩ R).card ≤ 2)
    (hd₁ : d₁ ∈ X) (hd₂ : d₂ ∈ Y)
    (hr₁ : r₁ ∈ X) (hr₂ : r₂ ∈ Y) :
    (A ∩ B).card = 2 ∧ Disjoint X Y ∧ d₁ ≠ d₂ ∧ r₁ ≠ r₂ := by
  have hLeafLower := leaf_intersection_lower_bound V A B hAV hBV hV hA hB
  have hInterDecomp : S ∩ R = (A ∩ B) ∪ (X ∩ Y) := by
    ext x
    simp only [hS, hR, mem_inter, mem_union]
    constructor
    · rintro ⟨hLeft, hRight⟩
      rcases hLeft with hxa | hxX
      · rcases hRight with hxb | hxY
        · exact Or.inl ⟨hxa, hxb⟩
        · exact False.elim ((Finset.disjoint_left.mp hYV) (hAV hxa) hxY)
      · rcases hRight with hxb | hxY
        · exact False.elim ((Finset.disjoint_left.mp hXV) (hBV hxb) hxX)
        · exact Or.inr ⟨hxX, hxY⟩
    · rintro (⟨hxa, hxb⟩ | ⟨hxX, hxY⟩)
      · exact ⟨Or.inl hxa, Or.inl hxb⟩
      · exact ⟨Or.inr hxX, Or.inr hxY⟩
  have hDisjInter : Disjoint (A ∩ B) (X ∩ Y) := by
    apply Finset.disjoint_left.mpr
    intro x hxAB hxXY
    exact (Finset.disjoint_left.mp hXV) (hAV (mem_inter.mp hxAB).1) (mem_inter.mp hxXY).1
  have hInterCard := congrArg Finset.card hInterDecomp
  rw [card_union_of_disjoint hDisjInter] at hInterCard
  have hNoNonmark : (X ∩ Y).card = 0 := by omega
  have hLeafExact : (A ∩ B).card = 2 := by omega
  have hXY : Disjoint X Y := Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hNoNonmark)
  have hdNe : d₁ ≠ d₂ := by
    intro hEq
    have : d₁ ∈ X ∩ Y := mem_inter.mpr ⟨hd₁, hEq ▸ hd₂⟩
    rw [card_eq_zero.mp hNoNonmark] at this
    simpa using this
  have hrNe : r₁ ≠ r₂ := by
    intro hEq
    have : r₁ ∈ X ∩ Y := mem_inter.mpr ⟨hr₁, hEq ▸ hr₂⟩
    rw [card_eq_zero.mp hNoNonmark] at this
    simpa using this
  exact ⟨hLeafExact, hXY, hdNe, hrNe⟩

end Erdos151.Order67
