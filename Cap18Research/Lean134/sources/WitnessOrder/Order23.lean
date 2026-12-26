import WitnessOrder.FourTens

/-! The only fact from the small-star path used in the sharp-density argument
is eleven_heavy from WitnessOrder.SmallStars. -/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}


theorem eleven_heavy (k : Q.CliqueFree 4) (m : Minimal Q) (d : Q.degree x = 11)
    (all : ∀ v ∈ Q.neighborFinset x, Nonempty (Kept Q (Q.neighborFinset x) v)) :
    5 ≤ (heavy Q (Q.neighborFinset x)).card := by
  let H := Q.neighborFinset x
  let L := lights Q H
  let B := H \ L
  have card : H.card = 11 := (card_neighborFinset_eq_degree ..).trans d
  have sub : L ⊆ H := filter_subset _ _
  have sizes : B.card + L.card = H.card := card_sdiff_add_card_eq_card sub
  have inside : B ⊆ H := sdiff_subset
  have light (y) (hy : y ∈ L) : 1 ≤ into Q B y := by
    have a : degIn Q L y ≤ 1 := eleven_light k (Subset.refl H) (two_link m x) card all hy
    have b : 2 ≤ degIn Q H y := two_link m x y (sub hy)
    have t : degIn Q L y + degIn Q B y = degIn Q H y := deg_split Q sub y
    rw [valence]
    omega
  have heavyB (y) (hy : y ∈ B) : into Q L y ≤ 2 := by
    obtain ⟨r⟩ := all y (inside hy)
    have t : degIn Q L y + 1 ≤ r.gone.card := r.light_bound
    have := r.space
    rw [card_neighborFinset_eq_degree] at this
    rw [valence]
    omega
  rw [← sdiff_lights k m (neighbors_in Q x)]
  change 5 ≤ B.card
  by_contra! few
  have t := sum_le_sum light
  rw [sum_const,nsmul_eq_mul,mul_one] at t
  have tot := sum_le_sum heavyB
  rw [sum_const,nsmul_eq_mul] at tot
  change cutMass Q B L ≤ _ at tot
  rw [cross_comm] at tot
  obtain ⟨v,hv,high⟩ : ∃ v ∈ B, 2 ≤ degIn Q L v := by
    by_contra! low
    have b := link_mono (Q := Q) (Z := L) (A := B) (u := 1) (fun i hi => by
      have := low i hi
      omega)
    rw [cross_comm] at b
    change _ ≤ cutMass Q L B at t
    omega
  obtain ⟨y,hy,z,hz,ne,vy,vz⟩ := two_iff.mp high
  obtain ⟨r⟩ := all v (inside hv)
  have out {i j} (hi : i ∈ L) (hj : j ∈ L) (vi : Q.Adj v i) (vj : Q.Adj v j)
      (diff : i ≠ j) : 2 ≤ into Q B i := by
    have zero : degIn Q L i = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨ut,e⟩ := mem_filter.mp hu
      have uv : u ≠ v := fun eq => (mem_sdiff.mp hv).2 (eq ▸ ut)
      have uj : u ≠ j := fun eq => tf_link k (Subset.refl H) v i j
        (inside hv) (sub hi) (sub hj) ⟨vi,eq ▸ e,vj.symm⟩
      have gone := r.spread _ r.selected _ (sub hi) (mem_filter.mp hi).2 vi
      exact r.no_three (by rwa [card_neighborFinset_eq_degree]) gone
        (r.spread _ r.selected _ (sub hj) (mem_filter.mp hj).2 vj)
        (r.spread _ gone _ (sub ut) (mem_filter.mp ut).2 e) vi.ne.symm vj.ne.symm uv
        diff e.ne uj.symm
    have t : degIn Q L i + degIn Q B i = degIn Q H i := deg_split Q sub i
    have a : 2 ≤ degIn Q H i := two_link m x i (sub hi)
    rw [valence]
    omega
  have payer (i) (hi : i ∈ L) :
      (1 : ℤ) + (if i ∈ ({y,z} : Finset _) then 1 else 0) ≤ into Q B i := by
    split
    next cond =>
      rcases mem_insert.mp cond with rfl|q
      · exact out hy hz vy vz ne
      obtain rfl := mem_singleton.mp q
      exact out hz hy vz vy ne.symm
    simpa using light i hi
  have p := sum_le_sum payer
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (insert_subset hy (singleton_subset_iff.mpr hz)),sum_const,
    nsmul_eq_mul,mul_one,card_pair ne] at p
  change _ ≤ cutMass Q L B at p
  omega

end
end Erdos151.GeneralLower.Order27
