import Order67Reduction

/-! Two disjoint independent triples in an independence-four set have a two-edge matching. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

theorem two_independent_triples_matching_of_alpha_four (D A B : Finset (Fin 67))
    (hA : A ⊆ D) (hB : B ⊆ D) (hAB : Disjoint A B)
    (hAind : G.IsIndepSet A) (hBind : G.IsIndepSet B) (hAcard : A.card = 3) (hBcard : B.card = 3)
    (hAlpha : ∀ T ⊆ D, G.IsIndepSet T → T.card ≤ 4) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ a' ∈ A, ∃ b' ∈ B,
      a ≠ a' ∧ b ≠ b' ∧ G.Adj a b ∧ G.Adj a' b' := by
  by_contra hNo
  have hFirst : ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
    by_contra hCross
    have hInd : G.IsIndepSet ((A ∪ B : Finset (Fin 67)) : Set (Fin 67)) := by
      intro a ha b hb hab hadj
      rcases mem_union.mp ha with haA | haB <;> rcases mem_union.mp hb with hbA | hbB
      · exact hAind haA hbA hab hadj
      · exact hCross ⟨a,haA,b,hbB,hadj⟩
      · exact hCross ⟨b,hbA,a,haB,hadj.symm⟩
      · exact hBind haB hbB hab hadj
    have hh := hAlpha (A ∪ B) (union_subset hA hB) hInd
    rw [card_union_of_disjoint hAB,hAcard,hBcard] at hh
    omega
  obtain ⟨a0,ha0,b0,hb0,hab0⟩ := hFirst
  by_cases hAway : ∃ a ∈ A, a ≠ a0 ∧ G.Adj a b0
  · obtain ⟨a1,ha1,ha10,ha1b0⟩ := hAway
    have hStar : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → b = b0 := by
      intro a ha b hb hab
      by_contra hbb
      by_cases haa : a = a0
      · subst a
        exact hNo ⟨a1,ha1,b0,hb0,a0,ha0,b,hb,ha10,Ne.symm hbb,ha1b0,hab⟩
      · exact hNo ⟨a0,ha0,b0,hb0,a,ha,b,hb,Ne.symm haa,Ne.symm hbb,hab0,hab⟩
    let T := A ∪ B.erase b0
    have hTsub : T ⊆ D := union_subset hA ((erase_subset _ _).trans hB)
    have hTind : G.IsIndepSet T := by
      intro a ha b hb hab hadj
      rcases mem_union.mp ha with haA | haB <;> rcases mem_union.mp hb with hbA | hbB
      · exact hAind haA hbA hab hadj
      · exact (mem_erase.mp hbB).1 (hStar a haA b (mem_erase.mp hbB).2 hadj)
      · exact (mem_erase.mp haB).1 (hStar b hbA a (mem_erase.mp haB).2 hadj.symm)
      · exact hBind (mem_erase.mp haB).2 (mem_erase.mp hbB).2 hab hadj
    have hDis : Disjoint A (B.erase b0) := hAB.mono_right (erase_subset _ _)
    have hTcard : T.card = 5 := by
      change (A ∪ B.erase b0).card = 5
      rw [card_union_of_disjoint hDis,card_erase_of_mem hb0,hAcard,hBcard]
    have hh := hAlpha T hTsub hTind
    omega
  · have hStar : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = a0 := by
      intro a ha b hb hab
      by_contra haa
      have hbb : b = b0 := by
        by_contra hbb
        exact hNo ⟨a0,ha0,b0,hb0,a,ha,b,hb,Ne.symm haa,Ne.symm hbb,hab0,hab⟩
      subst b
      exact hAway ⟨a,ha,haa,hab⟩
    let T := A.erase a0 ∪ B
    have hTsub : T ⊆ D := union_subset ((erase_subset _ _).trans hA) hB
    have hTind : G.IsIndepSet T := by
      intro a ha b hb hab hadj
      rcases mem_union.mp ha with haA | haB <;> rcases mem_union.mp hb with hbA | hbB
      · exact hAind (mem_erase.mp haA).2 (mem_erase.mp hbA).2 hab hadj
      · exact (mem_erase.mp haA).1 (hStar a (mem_erase.mp haA).2 b hbB hadj)
      · exact (mem_erase.mp hbA).1 (hStar b (mem_erase.mp hbA).2 a haB hadj.symm)
      · exact hBind haB hbB hab hadj
    have hDis : Disjoint (A.erase a0) B := hAB.mono_left (erase_subset _ _)
    have hTcard : T.card = 5 := by
      change (A.erase a0 ∪ B).card = 5
      rw [card_union_of_disjoint hDis,card_erase_of_mem ha0,hAcard,hBcard]
    have hh := hAlpha T hTsub hTind
    omega

#print axioms two_independent_triples_matching_of_alpha_four
end Erdos151.Order67.AfterIsolation
