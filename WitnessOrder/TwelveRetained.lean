import WitnessOrder.ClientFive

/-!
# The boundary at degree twelve

When every selection retains the centre, two heavy selections
together remove at most eight positions. The untouched positions
are light and closed under adjacency. One more selection there
would isolate a set of four in an eleven-position firm link.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}


theorem twelve_retained (k : Q.CliqueFree 4) (m : Minimal Q)
    (d : Q.degree x = 12)
    (all : ∀ v ∈ Q.neighborFinset x, Nonempty (Kept Q (Q.neighborFinset x) v)) :
    3 ≤ (heavy Q (Q.neighborFinset x)).card := by
  let H := Q.neighborFinset x
  change ∀ v ∈ H, Nonempty (Kept Q H v) at all
  have size : H.card = 12 := (card_neighborFinset_eq_degree ..).trans d
  have lo : 2 ≤ (heavy Q H).card := few_heavy_retained k m d.ge (by omega) all
  by_contra! few
  change (heavy Q H).card < 3 at few
  obtain ⟨a,b,_,pair⟩ := card_eq_two.mp (by omega : (heavy Q H).card = 2)
  have aa : a ∈ H := (mem_filter.mp (show a ∈ heavy Q H by simp [pair])).1
  have bb : b ∈ H := (mem_filter.mp (show b ∈ heavy Q H by simp [pair])).1
  obtain ⟨r⟩ := all a aa
  obtain ⟨s⟩ := all b bb
  let Z := H \ (r.gone ∪ s.gone)
  have light (i) (hi : i ∈ Z) : Q.degree i = 8 := by
    obtain ⟨here,off⟩ := mem_sdiff.mp hi
    have := minimum k m (neighbors_in Q x here)
    by_contra bad
    have g : i ∈ heavy Q H := mem_filter.mpr ⟨here,by omega⟩
    rw [pair,mem_insert,mem_singleton] at g
    rcases g with rfl|rfl
    · exact off (mem_union_left _ r.selected)
    · exact off (mem_union_right _ s.selected)
  have closed (i) (hi : i ∈ Z) (j) (hj : j ∈ H) (e : Q.Adj i j) : j ∈ Z := by
    obtain ⟨u,v⟩ := mem_sdiff.mp hi
    apply mem_sdiff.mpr
    refine ⟨hj,fun t => v ?_⟩
    rcases mem_union.mp t with l|l
    · exact mem_union_left _ (r.spread _ l _ u (light i hi) e.symm)
    · exact mem_union_right _ (s.spread _ l _ u (light i hi) e.symm)
  have pos : 0 < Z.card := by
    have := r.space
    have := s.space
    have := card_union_le r.gone s.gone
    unfold Z
    rw [card_sdiff_of_subset (union_subset r.loss s.loss)]
    omega
  obtain ⟨i,hi⟩ := card_pos.mp pos
  obtain ⟨t⟩ := all i (mem_sdiff.mp hi).1
  let B := Z ∩ t.gone
  have ne : B.Nonempty := ⟨i,mem_inter.mpr ⟨hi,t.selected⟩⟩
  have step (u) (hu : u ∈ B) (j) (hj : j ∈ H) (e : Q.Adj u j) : j ∈ B := by
    obtain ⟨uz,ut⟩ := mem_inter.mp hu
    have f := closed u uz j hj e
    exact mem_inter.mpr ⟨f,t.spread _ ut _ hj (light _ f) e⟩
  have le : B.card ≤ 4 := by
    have := t.space
    exact (card_le_card inter_subset_right).trans (by omega)
  have inside : B ⊆ H.erase a := by
    intro j hj
    obtain ⟨u,v⟩ := mem_sdiff.mp (mem_inter.mp hj).1
    exact mem_erase.mpr ⟨fun e => v (mem_union_left _ (e.symm ▸ r.selected)),u⟩
  have total : (H.erase a).card = 11 := by rw [card_erase_of_mem aa,size]
  have lb := small_part k (Subset.refl H) (two_link m x)
    (inside.trans (erase_subset ..)) ne step
  have := card_sdiff_add_card_eq_card inside
  have cut := r.after.exit_bound k ((erase_subset a H).trans (Subset.refl H)) inside le (by omega)
  have zero : cutMass Q B (H.erase a \ B) = 0 := by
    apply sum_eq_zero
    intro u hu
    rw [into_card,show (H.erase a \ B).filter (Q.Adj u) = ∅ from eq_empty_of_forall_notMem
      fun j hj => (mem_sdiff.mp (mem_filter.mp hj).1).2
        (step u hu j (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hj).1).1).2 (mem_filter.mp hj).2)]
    simp
  omega

end
end Erdos151.GeneralLower.Order27
