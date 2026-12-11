import Order67ThirteenHighTwelveNoPEightMixedOnePairDouble

/-! With five exterior centers, their numbers of zero, one and two leaves determine the count. -/
namespace Erdos151.Order67

open Finset

open Classical in
theorem rank_twelve_eight_leaf_count_by_fiber {X : Finset (Fin 67)} {d : Fin 67 → ℕ}
    (hBound : ∀ p ∈ X, d p ≤ 2) :
    let Z := X.filter fun p => d p = 0
    let S := X.filter fun p => d p = 1
    let D := X.filter fun p => d p = 2
    X.card = Z.card + S.card + D.card ∧ (∑ p ∈ X, d p) = S.card + 2 * D.card := by
  intro Z S D
  have hEq : X = Z ∪ (S ∪ D) := by
    ext p
    simp only [Z,S,D,mem_union,mem_filter]
    refine ⟨fun h => ?_,fun h => h.elim And.left (fun h => h.elim And.left And.left)⟩
    have hCap := hBound p h
    rcases (show d p = 0 ∨ d p = 1 ∨ d p = 2 by omega) with hz | hs | hd
    · exact Or.inl ⟨h,hz⟩
    · exact Or.inr (Or.inl ⟨h,hs⟩)
    · exact Or.inr (Or.inr ⟨h,hd⟩)
  have hDisjS : Disjoint S D := Finset.disjoint_left.mpr (fun _ hs hd => by
    have h1 := (mem_filter.mp hs).2
    have h2 := (mem_filter.mp hd).2
    omega)
  have hDisjZ : Disjoint Z (S ∪ D) := Finset.disjoint_left.mpr (fun _ hz hp => by
    have h0 := (mem_filter.mp hz).2
    rcases mem_union.mp hp with h | h
    · have h1 := (mem_filter.mp h).2
      omega
    · have h2 := (mem_filter.mp h).2
      omega)
  constructor
  · have h := congrArg Finset.card hEq
    rw [card_union_of_disjoint hDisjZ,card_union_of_disjoint hDisjS] at h
    omega
  · calc
      ∑ p ∈ X, d p = ∑ p ∈ Z ∪ (S ∪ D), d p := by rw [← hEq]
      _ = S.card + 2 * D.card := by
        rw [sum_union hDisjZ,sum_union hDisjS,
          sum_congr (s₂ := Z) rfl (fun p hp => (mem_filter.mp hp).2),
          sum_congr (s₂ := S) rfl (fun p hp => (mem_filter.mp hp).2),
          sum_congr (s₂ := D) rfl (fun p hp => (mem_filter.mp hp).2),
          sum_const,sum_const,sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul]
        omega

#print axioms rank_twelve_eight_leaf_count_by_fiber
end Erdos151.Order67
