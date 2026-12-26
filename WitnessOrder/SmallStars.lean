import WitnessOrder.Exterior94
import WitnessOrder.SmallDensity

/-!
# Small-star arithmetic at order 23

The pooled exterior budget bounds the whole degree sum. A retained
centre can propagate only a few absences to light positions.
In particular the degree-eleven case is impossible.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}


variable {R : SimpleGraph (Fin 67)} {a : Fin 67}

theorem envelope_size (k : Q.CliqueFree 4) (m : Minimal Q) (lim : Envelope Q 0)
    (q : order Q = 23) :
    Q.edgeFinset.card ≤ 105 ∧
    11*load Q (sites Q) + 3*(large Q (sites Q)).card ≤ 299 := by
  have point (i) (hi : i ∈ sites Q) :
      11*wt Q i + (if 10 ≤ Q.degree i then 3 else 0) + load Q (Q.neighborFinset i) ≤
        13 + Q.degree i * wt Q i := by
    have price := (lim i hi).1
    have lo := minimum k m hi
    have ds : Q.degree i = 8 ∨ Q.degree i = 9 ∨ Q.degree i = 10 ∨ Q.degree i = 11 := by
      by_contra! ne
      have far : 13 ≤ Q.degree i ∨ Q.degree i = 12 := by omega
      rcases far with f|e
      · have : limit94 (Q.degree i) = 0 := by unfold limit94; split <;> omega
        omega
      simp [e,limit94] at price
    rcases ds with h|h|h|h <;> norm_num [wt,h,limit94] at price ⊢ <;> omega
  have t := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul,
    reverse_load,sum_add_distrib,sum_const,smul_eq_mul,sites_card,q] at t
  have e := total_load k m
  unfold load large at *
  omega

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

theorem small_top (k : R.CliqueFree 4) (m : Minimal R) (lim : Envelope R 0)
    (small : R.edgeFinset.card ≤ 105) (i) (hi : i ∈ sites R) : R.degree i ≤ 10 := by
  have bound (u) (hu : u ∈ sites R) : R.degree u ≤ 11 := by
    have := (lim u hu).1
    unfold limit94 at this
    split at this <;> omega
  by_contra! large
  have d : R.degree i = 11 := le_antisymm (bound i hi) large
  let H := R.neighborFinset i
  have sum : load R H ≤ 4 := by
    have b := (lim i hi).1
    rw [d] at b
    change load R H + 2 ≤ 6 + 2*0 at b
    omega
  have few := (heavy_load R H).trans sum
  have split := split_light k m (neighbors_in R i)
  have size : H.card = 11 := (card_neighborFinset_eq_degree ..).trans d
  change (lights R H).card + (heavy R H).card = H.card at split
  apply few.not_gt
  apply eleven_heavy k m d
  intro v hv
  obtain ⟨r⟩ := responds67 k m (fun y hy => (bound y hy).trans (by decide)) i v hv
  by_cases b : i ∈ sites r.residual
  · exact r.kept b
  have sub : lights R H ⊆ H := filter_subset _ _
  have ms : mass R (lights R H) ≤ (lights R H).card * ((4 : ℕ) : ℤ) := by
    apply link_mono
    intro j hj
    obtain ⟨u,t⟩ := mem_filter.mp hj
    have h : degIn R H j + 4 ≤ R.degree j := common_bound k m ((mem_neighborFinset _ _ _).mp u)
    have := deg_mono R sub j
    omega
  have t := bill_of_missing k m r.sub r.sixty sub (r.no_light b) b
  rw [lossBill,card_neighborFinset_eq_degree] at t
  omega


end
end Erdos151.GeneralLower.Order27
