import NestedGraph

namespace Erdos151.Cap21.Nested
open Finset Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.GeneralAllowance Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}

theorem degree_loss (sup : ∀ ⦃x y⦄, G.Adj x y → x ∈ S ∧ y ∈ S)
    {x y} (hx : x ∈ outer G S y) :
    (graphDegree G y : ℤ) - graphDegree (restrict G (outer G S x)) y =
      ∑ z ∈ S.filter (G.Adj y), incidence G z x := by
  obtain ⟨hxS,ne,nxy⟩ := mem_outer.mp hx
  by_cases hy : y ∈ S
  · have hy' : y ∈ outer G S x := mem_outer.mpr ⟨hy,ne.symm,fun h => nxy h.symm⟩
    have sub : ∀ ⦃i j⦄, (restrict G (outer G S x)).Adj i j → i ∈ S ∧ j ∈ S :=
      fun _ _ e => ⟨(mem_outer.mp e.2.1).1,(mem_outer.mp e.2.2).1⟩
    rw [← supported_degree sup,← supported_degree sub,Finset.sum_filter]
    unfold into
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    have adj : (restrict G (outer G S x)).Adj y z ↔ G.Adj y z ∧ z ∈ outer G S x :=
      ⟨fun e => ⟨e.1,e.2.2⟩,fun e => ⟨e.1,hy',e.2⟩⟩
    by_cases yz : G.Adj y z
    · have xn : x ≠ z := fun e => nxy (e.symm ▸ yz)
      by_cases xz : G.Adj x z <;>
        simp [incidence,adj,yz,mem_outer,hz,xn,xz,G.adj_comm z x]
    · simp [incidence,adj,yz]
  · have none : ∀ z, ¬ G.Adj y z := fun z e => hy (sup e).1
    have nr : ∀ z, ¬ (restrict G (outer G S x)).Adj y z := fun z e => none z e.1
    simp [graphDegree,none,nr]

theorem lost_sum (sup : ∀ ⦃x y⦄, G.Adj x y → x ∈ S ∧ y ∈ S)
    (tf : G.CliqueFree 3) {y} (hy : y ∈ S) :
    (∑ x ∈ outer G S y, ((graphDegree G y : ℤ) - graphDegree (restrict G (outer G S x)) y)) =
    ∑ z ∈ S.filter (G.Adj y), ((graphDegree G z : ℤ) - 1) := by
  rw [Finset.sum_congr rfl (fun x hx => degree_loss sup hx),Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  have yz := (Finset.mem_filter.mp hz).2
  have no : y ∉ outer G S y := by simp [mem_outer]
  have sub : insert y (outer G S y) ⊆ S := Finset.insert_subset hy fun _ h => (mem_outer.mp h).1
  have eq : (∑ x ∈ insert y (outer G S y), incidence G z x) = into G S z := by
    apply Finset.sum_subset sub
    intro x hx ho
    have yx : G.Adj y x := by
      by_contra h
      exact ho (mem_insert_of_mem (mem_outer.mpr ⟨hx,fun e => ho (mem_insert.mpr (Or.inl e.symm)),h⟩))
    have nx : ¬ G.Adj z x := fun e => tf {y,z,x}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨yz,yx,e⟩)
    simp [incidence,nx]
  rw [Finset.sum_insert no,supported_degree sup,
    show incidence G z y = 1 by simp [incidence,yz.symm]] at eq
  omega

theorem outer_comm (f : Fin n → Fin n → ℤ) :
    (∑ x ∈ S, ∑ y ∈ outer G S x, f x y) = ∑ y ∈ S, ∑ x ∈ outer G S y, f x y := by
  let R := fun x y => x ≠ y ∧ ¬ G.Adj x y
  have eq (x) : outer G S x = S.filter (R x) := by ext; simp only [mem_outer,mem_filter,R]
  simp_rw [eq]
  exact swap_sum R (fun x y => by simp only [R,ne_comm,G.adj_comm]) S f

theorem reverse_charge (sup : ∀ ⦃x y⦄, G.Adj x y → x ∈ S ∧ y ∈ S)
    (r : ℕ → ℤ) (anti : ∀ x ∈ S, ∀ y ∈ S, graphDegree G x ≤ graphDegree G y →
      r (graphDegree G y) ≤ r (graphDegree G x)) :
    (∑ x ∈ S, r (graphDegree G x) * graphDegree G x * ((graphDegree G x : ℤ)-1)) ≤
      ∑ x ∈ S, r (graphDegree G x) *
        ∑ y ∈ S.filter (G.Adj x), ((graphDegree G y : ℤ)-1) := by
  let f := fun (x y : Fin n) => r (graphDegree G x) * ((graphDegree G y : ℤ)-1)
  have pt (x) (hx : x ∈ S) (y) (hy : y ∈ S.filter (G.Adj x)) :
      f x x + f y y ≤ f x y + f y x := by
    have h := (Finset.mem_filter.mp hy).1
    dsimp [f]
    rcases le_total (graphDegree G x) (graphDegree G y) with u | u
    · nlinarith [anti x hx y h u]
    · nlinarith [anti y h x hx u]
  have bound := Finset.sum_le_sum (s:=S) fun x hx => Finset.sum_le_sum (pt x hx)
  have a := swap_sum G.Adj G.adj_comm S (fun x _ => f x x)
  have b := swap_sum G.Adj G.adj_comm S f
  simp only [Finset.sum_add_distrib] at bound
  rw [← a,← b] at bound
  have h : (∑ x ∈ S, ∑ _y ∈ S.filter (G.Adj x), f x x) ≤
      ∑ x ∈ S, ∑ y ∈ S.filter (G.Adj x), f x y := by omega
  simp only [Finset.sum_const,nsmul_eq_mul,card_neigh sup,f,← Finset.mul_sum] at h
  simpa only [mul_assoc,mul_left_comm,mul_comm] using h

#print axioms lost_sum
#print axioms reverse_charge
end
end Erdos151.Cap21.Nested
