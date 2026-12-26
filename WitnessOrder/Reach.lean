import WitnessOrder.Survival

/-!
# Propagation when the centre survives

A retained centre has at least eight positions left. Propagation
through degree-eight positions then forces a missing centre if
too much of a link of order 11, 12 or 13 is light.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}


theorem sdiff_lights (k : Q.CliqueFree 4) (m : Minimal Q) (sub : H ⊆ sites Q) :
    H \ lights Q H = heavy Q H := by
  ext i
  simp only [lights,heavy,mem_sdiff,mem_filter]
  by_cases t : i ∈ H
  · simp only [t,true_and]
    have := minimum k m (sub t)
    omega
  simp [t]

theorem eleven_retained (k : Q.CliqueFree 4) (m : Minimal Q)
    (d : Q.degree x = 11) (all : ∀ v ∈ Q.neighborFinset x, Nonempty (Kept Q (Q.neighborFinset x) v)) :
    (lights Q (Q.neighborFinset x)).card ≤ 7 := by
  let H := Q.neighborFinset x
  let L := lights Q H
  have size : H.card = 11 := (card_neighborFinset_eq_degree ..).trans d
  have sub : L ⊆ H := filter_subset _ _
  have low (y) (hy : y ∈ L) : 1 ≤ into Q (H \ L) y := by
    have a : degIn Q L y ≤ 1 := eleven_light k (Subset.refl H) (two_link m x) size all hy
    have b : 2 ≤ degIn Q H y := two_link m x y (sub hy)
    have c := deg_split Q sub y
    rw [valence]
    omega
  have high (y) (hy : y ∈ H \ L) : into Q L y ≤ 2 := by
    obtain ⟨t⟩ := all y (mem_sdiff.mp hy).1
    have := t.space
    rw [card_neighborFinset_eq_degree] at this
    have b : degIn Q L y + 1 ≤ t.gone.card := t.light_bound
    rw [valence]
    omega
  have a := sum_le_sum low
  have b := sum_le_sum high
  rw [sum_const,nsmul_eq_mul,mul_one] at a
  rw [sum_const,nsmul_eq_mul] at b
  have h := a.trans ((cross_comm Q L (H \ L)).trans_le b)
  have := card_sdiff_add_card_eq_card sub
  change L.card ≤ 7
  omega

theorem small_part (k : Q.CliqueFree 4) (inside : H ⊆ Q.neighborFinset x)
    (two : TwoIn Q H) (sub : A ⊆ H) (ne : A.Nonempty)
    (closed : ∀ i ∈ A, ∀ j ∈ H, Q.Adj i j → j ∈ A) : 4 ≤ A.card := by
  by_contra! few
  have := cost_two sub k inside two ne (by omega)
  have z : cutMass Q A (H \ A) = 0 := by
    apply sum_eq_zero
    intro y hy
    rw [into_card,show (H \ A).filter (Q.Adj y) = ∅ from eq_empty_of_forall_notMem
      fun j hj => (mem_sdiff.mp (mem_filter.mp hj).1).2
        (closed y hy j (mem_sdiff.mp (mem_filter.mp hj).1).1 (mem_filter.mp hj).2)]
    simp
  omega

theorem few_heavy_retained (k : Q.CliqueFree 4) (m : Minimal Q)
    (lo : 12 ≤ Q.degree x) (hi : Q.degree x ≤ 13)
    (all : ∀ v ∈ Q.neighborFinset x, Nonempty (Kept Q (Q.neighborFinset x) v)) :
    2 ≤ (heavy Q (Q.neighborFinset x)).card := by
  let H := Q.neighborFinset x
  have size : H.card = Q.degree x := card_neighborFinset_eq_degree ..
  by_contra! few
  have lone : (heavy Q H).card ≤ 1 := by change (heavy Q H).card < 2 at few; omega
  obtain ⟨v,hv,only⟩ : ∃ v ∈ H, ∀ u ∈ H, u ≠ v → Q.degree u = 8 := by
    by_cases h : (heavy Q H).Nonempty
    · obtain ⟨v,hv⟩ := h
      refine ⟨v,(mem_filter.mp hv).1,fun u hu ne => ?_⟩
      have := minimum k m (neighbors_in Q x hu)
      have t : ¬ 9 ≤ Q.degree u := fun q => ne
        (card_le_one.mp lone _ (mem_filter.mpr ⟨hu,q⟩) _ hv)
      omega
    have t : H.Nonempty := card_pos.mp (by omega)
    obtain ⟨v,hv⟩ := t
    refine ⟨v,hv,fun u hu _ => ?_⟩
    have := minimum k m (neighbors_in Q x hu)
    have t : ¬ 9 ≤ Q.degree u := fun q => h ⟨_,mem_filter.mpr ⟨hu,q⟩⟩
    omega
  obtain ⟨r⟩ := all v hv
  have lost : 4 ≤ r.gone.card := by
    apply small_part k (Subset.refl _) (two_link m x) r.loss ⟨_,r.selected⟩
    intro i hi j hj e
    by_cases t : j = v
    · exact t.symm ▸ r.selected
    exact r.spread _ hi _ hj (only _ hj t) e
  have upper : r.link.card ≤ 9 := by
    have t := card_le_card (union_subset r.positions r.loss)
    rw [card_union_of_disjoint r.dis,card_neighborFinset_eq_degree] at t
    omega
  have big := r.big
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < r.link.card)
  obtain ⟨t⟩ := all u (r.positions hu)
  let B := r.link ∩ t.gone
  have sub : B ⊆ r.link := inter_subset_left
  have bh : B.Nonempty := ⟨_,mem_inter.mpr ⟨hu,t.selected⟩⟩
  have step (i) (hi : i ∈ B) (j) (hj : j ∈ r.link) (e : Q.Adj i j) : j ∈ B :=
    mem_inter.mpr ⟨hj,t.spread _ (mem_inter.mp hi).2 _ (r.positions hj)
      (only _ (r.positions hj) (fun eq => r.excludes (eq ▸ hj))) e⟩
  have b := small_part k r.positions r.two sub bh step
  have c : B.card ≤ 5 := by
    have := t.space
    rw [card_neighborFinset_eq_degree] at this
    exact (card_le_card inter_subset_right).trans (by omega)
  have rest := card_sdiff_add_card_eq_card sub
  have exit : 2 ≤ cutMass Q B (r.link \ B) := by
    by_cases d : B.card ≤ 4
    · exact r.firm.exit_bound k r.positions sub d (by omega)
    have e := r.firm.exit_bound k r.positions
      (show r.link \ B ⊆ r.link from sdiff_subset) (by omega)
      (by rw [Finset.sdiff_sdiff_eq_self sub]; omega)
    rw [Finset.sdiff_sdiff_eq_self sub,cross_comm] at e
    exact e
  have z : cutMass Q B (r.link \ B) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [into_card,show (r.link \ B).filter (Q.Adj i) = ∅ from eq_empty_of_forall_notMem
      fun j hj => (mem_sdiff.mp (mem_filter.mp hj).1).2
        (step i hi j (mem_sdiff.mp (mem_filter.mp hj).1).1 (mem_filter.mp hj).2)]
    simp
  omega

end
end Erdos151.GeneralLower.Order27
