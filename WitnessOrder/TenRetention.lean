import WitnessOrder.TightCuts

/-!
# Retention in a ten-position link

If every heavy selection keeps the centre, a light-light edge
can only belong to an isolated set of lights. It would survive in
a nine-position firm link and split off at zero cost.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}


theorem force_heavy_loss (k : Q.CliqueFree 4) (m : Minimal Q)
    (d : Q.degree x = 10) (small : Q.edgeFinset.card ≤ 105)
    (out : Outcomes Q (Q.neighborFinset x))
    (many : 4 ≤ (lights Q (Q.neighborFinset x)).card) :
    ∃ v ∈ heavy Q (Q.neighborFinset x), Lost Q (Q.neighborFinset x) v := by
  let H := Q.neighborFinset x
  let L := lights Q H
  let B := H \ L
  have size : H.card = 10 := (card_neighborFinset_eq_degree ..).trans d
  have sub : L ⊆ H := filter_subset _ _
  have sizes : B.card + L.card = H.card := card_sdiff_add_card_eq_card sub
  have inside : B ⊆ H := sdiff_subset
  have rev : B = heavy Q H := sdiff_lights k m (neighbors_in Q x)
  change 4 ≤ L.card at many
  by_contra! no
  have all (v) (hv : v ∈ B) : Nonempty (Kept Q H v) :=
    (out v (inside hv)).resolve_right (no v (rev ▸ hv))
  have edge : ∃ i ∈ L, ∃ j ∈ L, Q.Adj i j := by
    by_contra! absent
    have up (v) (hv : v ∈ B) : into Q L v ≤ 1 := by
      obtain ⟨r⟩ := all v hv
      have := r.space
      have t : degIn Q L v + 1 ≤ r.gone.card := r.light_bound
      rw [valence]
      omega
    have low (v) (hv : v ∈ L) : 2 ≤ into Q B v := by
      have zero : degIn Q L v = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
        fun j hj => absent v hv j (mem_filter.mp hj).1 (mem_filter.mp hj).2)
      have t : degIn Q L v + degIn Q B v = degIn Q H v := deg_split Q sub v
      have a : 2 ≤ degIn Q H v := two_link m x _ (sub hv)
      rw [valence]
      omega
    have p := (sum_le_sum low).trans ((cross_comm Q L B).trans_le (sum_le_sum up))
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at p
    omega
  have room : L.card ≤ 6 := by
    by_contra! high
    have retained (v) (hv : v ∈ H) : Nonempty (Kept Q H v) := by
      apply (out v hv).resolve_right
      rintro ⟨A,s,_,bill⟩
      have t := lost_size k (Subset.refl H) s small (by rw [card_neighborFinset_eq_degree,d]; decide)
        size.le bill
      have a : A ⊆ B := rev.symm ▸ s.heavy_sub
      have := card_le_card a
      have bal : (H \ A).card + A.card = H.card := card_sdiff_add_card_eq_card s.sub
      change (H \ A).card ≤ 6 at t
      omega
    obtain ⟨i,hi,j,hj,e⟩ := edge
    have z := ten_light (two_link m x) size retained hi
    exact (card_pos.mpr ⟨_,mem_filter.mpr ⟨hj,e⟩⟩).ne' z
  let T := L.filter fun i => ∃ j ∈ L, Q.Adj i j
  have inc : T ⊆ L := filter_subset _ _
  have ne : T.Nonempty := by
    obtain ⟨i,hi,h⟩ := edge
    exact ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
  have closed (i) (hi : i ∈ T) (j) (hj : j ∈ H) (e : Q.Adj i j) : j ∈ T := by
    obtain ⟨li,u,lu,f⟩ := mem_filter.mp hi
    by_cases t : j ∈ L
    · exact mem_filter.mpr ⟨t,i,li,e.symm⟩
    obtain ⟨r⟩ := all j (mem_sdiff.mpr ⟨hj,t⟩)
    have z := r.spread _ r.selected _ (sub li) (mem_filter.mp li).2 e.symm
    exact (f.ne (r.at_most_one size z (r.spread _ z _ (sub lu) (mem_filter.mp lu).2 f)
      e.ne (fun eq => t (eq ▸ lu)))).elim
  have lt := small_part k (Subset.refl H) (two_link m x) (inc.trans sub) ne closed
  have le := (card_le_card inc).trans room
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < B.card)
  obtain ⟨r⟩ := all v hv
  have used : T ⊆ H.erase v := fun i hi => mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp hv).2 (e ▸ inc hi),sub (inc hi)⟩
  have a := card_erase_add_one (inside hv)
  have exit := fine_cut k ((erase_subset v H).trans (Subset.refl H)) r.after used
    (by omega) (by omega) (by omega)
  have zero : cutMass Q T (H.erase v \ T) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [into_card,show (H.erase v \ T).filter (Q.Adj i) = ∅ from eq_empty_of_forall_notMem
      fun j hj => (mem_sdiff.mp (mem_filter.mp hj).1).2
        (closed i hi j (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hj).1).1).2 (mem_filter.mp hj).2)]
    simp
  omega


end
end Erdos151.GeneralLower.Order27
