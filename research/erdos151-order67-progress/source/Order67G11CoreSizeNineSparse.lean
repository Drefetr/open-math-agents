import Order67G11CoreSizeNineteen
import Order67G11CoreCover
import Order67TenAnchorResidueBudget

/-! At order nineteen some degree-nine vertex has a remainder of minimum
degree at most five. Otherwise every light vertex sees every heavy one. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph
open scoped Classical

variable {n : Nat} {G Q : SimpleGraph (Fin n)}

private theorem outside_three (core : Critical G Q) {v x : Fin n}
    (hx : x ∈ Q.neighborFinset v) :
    3 ≤ (((active Q \ insert v (Q.neighborFinset v)).filter (Q.Adj x))).card := by
  let R := active Q \ insert v (Q.neighborFinset v)
  let I := Q.neighborFinset x ∩ Q.neighborFinset v
  have vx := (Q.mem_neighborFinset _ _).mp hx
  have ind : Q.IsIndepSet I := by
    intro a ha b hb _ ab
    obtain ⟨xa,va⟩ := mem_inter.mp ha
    obtain ⟨xb,vb⟩ := mem_inter.mp hb
    exact no_adj_on_common_pair core.four vx ((Q.mem_neighborFinset _ _).mp va)
      ((Q.mem_neighborFinset _ _).mp xa) ((Q.mem_neighborFinset _ _).mp vb)
      ((Q.mem_neighborFinset _ _).mp xb) ab
  have low := core.unselected_ge_four_of_indep (active_of_adj vx) ind
  have sub : Q.neighborFinset x \ I ⊆ insert v (R.filter (Q.Adj x)) := by
    intro z hz
    rcases mem_sdiff.mp hz with ⟨h,ne⟩
    have xz := (Q.mem_neighborFinset _ _).mp h
    by_cases zv : z = v
    · exact mem_insert.mpr (Or.inl zv)
    have miss : z ∉ Q.neighborFinset v := fun y => ne (mem_inter.mpr ⟨h,y⟩)
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨active_of_adj xz,by simp [zv,miss]⟩,xz⟩)
  have bound := low.trans ((card_le_card sub).trans (card_insert_le _ _))
  exact Nat.le_of_succ_le_succ bound

private theorem missed_light (core : Critical G Q) (order : (active Q).card = 19) :
    ∃ v z, Q.degree v = 9 ∧ z ∈ active Q \ insert v (Q.neighborFinset v) ∧ Q.degree z < 9 := by
  have small (x) : Q.degree x ≤ 9 := by have := core.degree_add_ten x; omega
  have someLight : ∃ z ∈ active Q, Q.degree z < 9 := by
    by_contra! heavy
    have eq := sum_congr (s₁ := active Q) (s₂ := active Q) (f := fun x => Q.degree x)
      (g := fun _ => 9) rfl (fun x hx => le_antisymm (small x) (heavy x hx))
    rw [sum_degree_active,sum_const,smul_eq_mul,order] at eq
    omega
  obtain ⟨z,hz,low⟩ := someLight
  by_contra! bad
  have sees (v) (d : Q.degree v = 9) : Q.Adj z v := by
    by_contra h
    have ne : z ≠ v := by rintro rfl; omega
    have miss : z ∉ Q.neighborFinset v := fun m => h ((Q.mem_neighborFinset _ _).mp m).symm
    exact low.not_ge (bad v z d (mem_sdiff.mpr ⟨hz,by simp [miss,ne]⟩))
  obtain ⟨v,hv,dv⟩ := core.large
  have d := le_antisymm (small v) dv
  let R := active Q \ insert v (Q.neighborFinset v)
  have sub : R ⊆ Q.neighborFinset z := by
    intro x hx
    apply (Q.mem_neighborFinset _ _).mpr
    exact sees x (le_antisymm (small x) (bad v x d hx))
  have hcard : R.card = 9 := by
    have ss : insert v (Q.neighborFinset v) ⊆ active Q :=
      insert_subset hv (fun x h => active_of_adj ((Q.mem_neighborFinset _ _).mp h))
    unfold R
    rw [card_sdiff_of_subset ss,card_insert_of_notMem (Q.notMem_neighborFinset_self v),
      Q.card_neighborFinset_eq_degree,d,order]
  have up := card_le_card sub
  rw [hcard,Q.card_neighborFinset_eq_degree] at up
  omega

theorem Critical.sparse_nine (core : Critical G Q) (order : (active Q).card = 19) :
    ∃ v, let R := active Q \ insert v (Q.neighborFinset v)
         R.card = 9 ∧ ∃ z ∈ R, (R.filter (Q.Adj z)).card < 6 := by
  obtain ⟨v,z,dv,hz,dz⟩ := missed_light core order
  have hv : v ∈ active Q := mem_filter.mpr ⟨mem_univ _,by omega⟩
  let L := Q.neighborFinset v
  let R := active Q \ insert v L
  have lc : L.card = 9 := (Q.card_neighborFinset_eq_degree _).trans dv
  have rc : R.card = 9 := by
    have ss : insert v L ⊆ active Q :=
      insert_subset hv (fun x h => active_of_adj ((Q.mem_neighborFinset _ _).mp h))
    unfold R L
    rw [card_sdiff_of_subset ss,card_insert_of_notMem (Q.notMem_neighborFinset_self v),
      Q.card_neighborFinset_eq_degree,dv,order]
  refine ⟨v,rc,?_⟩
  change ∃ y ∈ R, (R.filter (Q.Adj y)).card < 6
  by_contra! all
  have lower := sum_le_sum (s := L) (f := fun _ => 3)
    (g := fun x => (R.filter (Q.Adj x)).card) (fun _ h => outside_three core h)
  rw [sum_const,smul_eq_mul,lc,sum_induced_cross_contacts_comm] at lower
  have each (y) (hy : y ∈ R) : (L.filter (Q.Adj y)).card + 6 ≤ Q.degree y := by
    have dis : Disjoint L R :=
      disjoint_left.mpr fun x hx h => (mem_sdiff.mp h).2 (mem_insert_of_mem hx)
    have sub : (L.filter (Q.Adj y)) ∪ (R.filter (Q.Adj y)) ⊆ Q.neighborFinset y := by
      intro x hx
      exact (Q.mem_neighborFinset _ _).mpr ((mem_union.mp hx).elim
        (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2))
    have h := card_le_card sub
    rw [card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _)),
      Q.card_neighborFinset_eq_degree] at h
    exact le_trans (Nat.add_le_add_left (all y hy) _) h
  have up := sum_lt_sum (s := R) (f := fun y => (L.filter (Q.Adj y)).card)
    (g := fun _ => 3) (fun y hy => by have := core.degree_add_ten y; have := each y hy; omega)
    ⟨z,hz,by have := each z hz; omega⟩
  rw [sum_const,smul_eq_mul,rc] at up
  omega

#print axioms Critical.sparse_nine
end Erdos151.Order67.G11Core
