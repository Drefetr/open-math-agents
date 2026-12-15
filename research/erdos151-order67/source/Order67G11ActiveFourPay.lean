import Order67G11ActiveFourTen

/-! A local sum bound for the prices received by one eight-valent core vertex. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring
open scoped Classical

variable {V : Type} [Fintype V] {L : SimpleGraph V}

theorem link_price_sum (order : Fintype.card V = 8) (tri : L.CliqueFree 3)
    (bad : ¬DegreeEight.NearBipartite L) (lo : ∀ v, 2 ≤ L.degree v)
    (H : Finset V) (p : V → Nat)
    (pay : ∀ v, p v + L.degree v + (if v ∈ H then 1 else 0) ≤ 17)
    (pair : ∀ v, p v = 15 → L.neighborFinset v ⊆ H) :
    ∑ v, p v ≤ 113 := by
  by_contra! big
  have mass : 20 ≤ ∑ v, L.degree v := by
    rw [L.sum_degrees_eq_twice_card_edges]
    have := ten_link_edges order tri bad lo; omega
  have hh : H.card ≤ 2 := by
    have total := sum_le_sum (s:=univ) (fun v _ => pay v)
    rw [sum_add_distrib,sum_add_distrib,← card_filter,sum_const,smul_eq_mul,card_univ,order,
      show univ.filter (fun v => v ∈ H) = H by ext; simp] at total
    omega
  let D := univ.filter (fun v => p v = 15)
  have dm (v) : v ∈ D ↔ p v = 15 := by simp [D]
  have hi (v) : p v ≤ 15 := by have := pay v;have := lo v;omega
  have dd : 2 ≤ D.card := by
    have b (v) (_ : v ∈ univ) : p v ≤ 14 + (if p v = 15 then 1 else 0) := by
      have := hi v;split <;> omega
    have h := sum_le_sum b
    rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,card_univ,order] at h
    unfold D;omega
  have drow (v) (hv : v ∈ D) : L.neighborFinset v = H := by
    apply eq_of_subset_of_card_le (pair v ((dm v).mp hv))
    rw [card_neighborFinset_eq_degree]; exact hh.trans (lo v)
  have hsub (v) (hv : v ∈ H) : D ⊆ L.neighborFinset v := by
    intro u hu
    rw [mem_neighborFinset,adj_comm,← mem_neighborFinset,drow u hu]
    exact hv
  have hd : Disjoint H D := by
    refine disjoint_left.mpr fun v h d => ?_
    have z := pay v; rw [if_pos h,(dm v).mp d] at z;have := lo v;omega
  have hs : H.card = 2 := by
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < D.card by omega)
    rw [← drow v hv,card_neighborFinset_eq_degree]
    have := lo v;rw [← drow v hv,card_neighborFinset_eq_degree] at hh;omega
  have bonus (v) (_ : v ∈ univ) :
      p v + (if v ∈ H then L.degree v else 0) ≤
        14 + (if v ∈ D then 1 else 0) + (if v ∈ H then 2 else 0) := by
    have z := pay v
    have := hi v
    simp only [dm]
    split_ifs at * <;> omega
  have tally := sum_le_sum bonus
  rw [sum_add_distrib,← sum_filter,sum_add_distrib,sum_add_distrib,← card_filter,← sum_filter,
    sum_const,smul_eq_mul,card_univ,order,
    show univ.filter (fun v => v ∈ H) = H by ext; simp,
    show univ.filter (fun v => v ∈ D) = D by ext; simp,sum_const,smul_eq_mul,hs] at tally
  have gap (v) (hv : v ∈ H) : D.card ≤ L.degree v := by
    simpa using card_le_card (hsub v hv)
  have lower := sum_le_sum gap
  rw [sum_const,smul_eq_mul,hs] at lower
  have ds : D.card = 2 := by omega
  have hrow (v) (hv : v ∈ H) : L.neighborFinset v = D := by
    symm
    apply eq_of_subset_of_card_le (hsub v hv)
    rw [card_neighborFinset_eq_degree,ds]
    have slice := sum_le_sum (s:=H.erase v) (fun w _ => lo w)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hv,hs] at slice
    rw [← add_sum_erase _ _ hv] at tally
    omega
  let T := (H ∪ D)ᶜ
  have size : T.card = 4 := by
    unfold T
    rw [card_compl,order,card_union_of_disjoint hd,hs,ds]
  have sub (v) (hv : v ∈ T) : L.neighborFinset v ⊆ T := by
    intro w hw
    rw [mem_neighborFinset,adj_comm,← mem_neighborFinset] at hw
    refine mem_compl.mpr fun mem => (mem_compl.mp hv) ?_
    rcases mem_union.mp mem with h|d
    · rw [hrow w h] at hw;exact mem_union_right _ hw
    rw [drow w d] at hw; exact mem_union_left _ hw
  have bound (v) (_ : v ∈ univ) : L.degree v ≤ 2 := by
    by_cases hv : v ∈ H ∪ D
    · rw [← card_neighborFinset_eq_degree]
      rcases mem_union.mp hv with h|d
      · rw [hrow _ h,ds]
      rw [drow _ d,hs]
    have vt := mem_compl.mpr hv
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (L.neighborFinset v).card by
      rw [card_neighborFinset_eq_degree];have := lo v;omega)
    have vw := (L.mem_neighborFinset _ _).mp hw
    have sep : Disjoint (L.neighborFinset v) (L.neighborFinset w) := by
      refine disjoint_left.mpr fun z vz wz => ?_
      exact tri _ (is3Clique_triple_iff.mpr ⟨vw,(L.mem_neighborFinset _ _).mp vz,
        (L.mem_neighborFinset _ _).mp wz⟩)
    have h := card_le_card (union_subset (sub v vt) (sub w (sub v vt hw)))
    rw [card_union_of_disjoint sep,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,
      size] at h
    have := lo w
    omega
  have top := sum_le_sum bound
  rw [sum_const,smul_eq_mul,card_univ,order] at top
  omega

#print axioms link_price_sum
end Erdos151.Order67.G11Core
