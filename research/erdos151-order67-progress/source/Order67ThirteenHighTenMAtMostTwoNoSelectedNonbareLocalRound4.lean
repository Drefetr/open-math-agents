import Order67ThirteenHighTenMAtMostTwoNoSelectedRootAmbientCallerRound4
import Order67ThirteenHighTenMAtMostTwoNoSelectedPrivateMateNeighborsRound4

/-! Nonbare neighbors of the shared anchor require additional ordinary contacts. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.TwelveHighEleven (nonbareOrdinary)
noncomputable section
variable {G : SimpleGraph (Fin 67)}
open Classical in
theorem thirteen_ten_three_neighbors_force_second_anchor_round4
    (hG : G.CliqueFree 4) {I W : Finset (Fin 67)} {w : Fin 67}
    (hLocal : OrdinaryLocal G I) (hw : w ∈ I)
    (hOut : Disjoint W I) (hThree : 3 ≤ W.card)
    (hAdj : ∀ x ∈ W, G.Adj x w) :
    ∃ x ∈ W, ∃ a ∈ I.erase w, G.Adj x a := by
  let F := AtMostFiveHigh.fiber G I W w
  have hFsub : F ⊆ W := filter_subset _ _
  have hClique : G.IsClique (F : Set (Fin 67)) := by
    intro x hx y hy hne
    have hxI : x ∉ I := fun hxI => (Finset.disjoint_left.mp hOut) (hFsub hx) hxI
    have hyI : y ∉ I := fun hyI => (Finset.disjoint_left.mp hOut) (hFsub hy) hyI
    exact hLocal.2 w hw x y (AtMostFiveHigh.fiber_private hx hxI) (AtMostFiveHigh.fiber_private hy hyI) hne
  have hCap : F.card ≤ 2 := AtMostFiveHigh.fiber_card_le_two hG hClique
  have hn : ¬ W ⊆ F := fun h => by have hh := card_le_card h; omega
  obtain ⟨x,hxW,hxF⟩ := not_subset.mp hn
  refine ⟨x,hxW,?_⟩
  by_contra hn'
  have hEq : I.filter (G.Adj x) = {w} := by
    ext a
    constructor
    · intro ha
      obtain ⟨haI,hxa⟩ := mem_filter.mp ha
      by_cases haw : a = w
      · simpa [haw]
      · exact (hn' ⟨a,mem_erase.mpr ⟨haw,haI⟩,hxa⟩).elim
    · intro ha
      have he := mem_singleton.mp ha
      subst a
      exact mem_filter.mpr ⟨hw,hAdj x hxW⟩
  exact hxF (mem_filter.mpr ⟨hxW,hEq⟩)

open Classical in
theorem thirteen_ten_pinned_nonbare_neighbors_two_rows_round4
    (hG : G.CliqueFree 4) {K J : Finset (Fin 67)} {w : Fin 67}
    (hKL : OrdinaryLocal G K) (hJL : OrdinaryLocal G J)
    (hwK : w ∈ K) (hwJ : w ∈ J)
    (hThree : 3 ≤ (nonbareOrdinary G w).card)
    (hOut : nonbareOrdinary G w ⊆ univ \ (K ∪ J)) :
    (∃ x ∈ nonbareOrdinary G w, ∃ a ∈ K.erase w, G.Adj x a) ∧
    (∃ x ∈ nonbareOrdinary G w, ∃ a ∈ J.erase w, G.Adj x a) := by
  have hAdj : ∀ x ∈ nonbareOrdinary G w, G.Adj x w := by
    intro x hx
    have hh := (mem_filter.mp hx).1
    have h : G.Adj w x := by simpa [G.mem_neighborFinset] using hh
    exact h.symm
  have hK : Disjoint (nonbareOrdinary G w) K := Finset.disjoint_left.mpr fun x hx hxK =>
    (mem_sdiff.mp (hOut hx)).2 (mem_union_left J hxK)
  have hJ : Disjoint (nonbareOrdinary G w) J := Finset.disjoint_left.mpr fun x hx hxJ =>
    (mem_sdiff.mp (hOut hx)).2 (mem_union_right K hxJ)
  exact ⟨thirteen_ten_three_neighbors_force_second_anchor_round4 hG hKL hwK hK hThree hAdj,
    thirteen_ten_three_neighbors_force_second_anchor_round4 hG hJL hwJ hJ hThree hAdj⟩

#print axioms thirteen_ten_three_neighbors_force_second_anchor_round4
#print axioms thirteen_ten_pinned_nonbare_neighbors_two_rows_round4
end
end Erdos151.Order67.ElevenHighThirteen
