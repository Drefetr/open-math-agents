import Order67ThirteenHighTwelveIndependentFourBareMissClique

/-! A private triple must meet each disjoint independent four-row in two bare vertices. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {D T A : Finset (Fin 67)}

theorem independent_four_forces_two_triple_bare_hits
    (hSafe : ∀ V ⊆ D, Safe G V → V.card ≤ 5)
    (hTsub : T ⊆ D) (hTind : G.IsIndepSet T) (hTcard : T.card = 4)
    (hAsub : A ⊆ D) (hAind : G.IsIndepSet A) (hAcard : A.card = 3)
    (hDis : Disjoint A T) :
    2 ≤ (A.filter fun a => 0 < bareContacts G T a).card := by
  let F := (D \ T).filter fun x => bareContacts G T x = 0
  let B := A.filter fun a => 0 < bareContacts G T a
  have hFC := independent_four_bare_miss_is_clique hSafe hTsub hTind hTcard
  have hSmall : (A ∩ F).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra hxy
    have hAdj := hFC (mem_inter.mp hx).2 (mem_inter.mp hy).2 hxy
    exact hAind (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxy hAdj
  have hEq : A \ F = B := by
    ext a
    simp only [B,F,mem_sdiff,mem_filter]
    constructor
    · intro ha
      refine ⟨ha.1,?_⟩
      have haT : a ∉ T := (Finset.disjoint_left.mp hDis ha.1)
      have hn : bareContacts G T a ≠ 0 := fun hz => ha.2 ⟨⟨hAsub ha.1,haT⟩,hz⟩
      omega
    · intro ha
      exact ⟨ha.1,fun hf => by have hh := hf.2; omega⟩
  have hPart := card_sdiff_add_card_inter A F
  rw [hEq,hAcard] at hPart
  change 2 ≤ B.card
  omega

theorem triple_hits_two_independent_four_rows
    {R : Finset (Fin 67)}
    (hSafe : ∀ V ⊆ D, Safe G V → V.card ≤ 5)
    (hTsub : T ⊆ D) (hTind : G.IsIndepSet T) (hTcard : T.card = 4)
    (hRsub : R ⊆ D) (hRind : G.IsIndepSet R) (hRcard : R.card = 4)
    (hAsub : A ⊆ D) (hAind : G.IsIndepSet A) (hAcard : A.card = 3)
    (hAT : Disjoint A T) (hAR : Disjoint A R) :
    ∃ a ∈ A, 0 < bareContacts G T a ∧ 0 < bareContacts G R a := by
  let B := A.filter fun a => 0 < bareContacts G T a
  let C := A.filter fun a => 0 < bareContacts G R a
  have hB : 2 ≤ B.card := independent_four_forces_two_triple_bare_hits hSafe hTsub hTind hTcard hAsub hAind hAcard hAT
  have hC : 2 ≤ C.card := independent_four_forces_two_triple_bare_hits hSafe hRsub hRind hRcard hAsub hAind hAcard hAR
  have hUnion : (B ∪ C).card ≤ A.card := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hPart := card_union_add_card_inter B C
  have hPos : 0 < (B ∩ C).card := by omega
  obtain ⟨a,ha⟩ := card_pos.mp hPos
  have haB := mem_filter.mp (mem_inter.mp ha).1
  have haC := mem_filter.mp (mem_inter.mp ha).2
  exact ⟨a,haB.1,haB.2,haC.2⟩

#print axioms independent_four_forces_two_triple_bare_hits
#print axioms triple_hits_two_independent_four_rows
end Erdos151.Order67.AfterIsolation
