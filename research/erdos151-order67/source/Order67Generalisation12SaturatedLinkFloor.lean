import Order67Generalisation12DegreeTwoFloor
import Order67Generalisation12LinkReach

/-! The non-linear term of the G12 link bound follows from the leaf, degree-two and minimum-three alternatives. -/
namespace Erdos151.Order67.LinkBounds
open Finset SimpleGraph
open scoped Classical

theorem leaf_forces_universal {n : Nat} (G : SimpleGraph (Fin n)) (h2 : DiameterTwo G) (r a : Fin n)
    (row : G.neighborFinset r={a}) : G.degree a=n-1 := by
  classical
  have ra : G.Adj r a := (G.mem_neighborFinset _ _).mp (row ▸ mem_singleton_self a)
  have all (x : Fin n) (xa : x≠a) : G.Adj a x := by
    by_cases xr : x=r
    · exact xr ▸ ra.symm
    have nr : ¬G.Adj r x := fun h => xa (mem_singleton.mp (row ▸ (G.mem_neighborFinset _ _).mpr h))
    obtain ⟨w,rw',xw⟩ := h2 r x (Ne.symm xr) nr
    have wa : w=a := mem_singleton.mp (row ▸ (G.mem_neighborFinset _ _).mpr rw')
    exact wa ▸ xw.symm
  have eq : G.neighborFinset a=univ.erase a := by
    ext x
    simp only [mem_neighborFinset,mem_erase,mem_univ,and_true]
    exact ⟨fun h => h.ne.symm,all x⟩
  rw [←G.card_neighborFinset_eq_degree,eq,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

theorem nonlinear_saturated_link_floor {n k : Nat} (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3)
    (h2 : DiameterTwo G) (hn : 2≤n) (cap : ∀ v, G.degree v≤k) :
    min ((3*n+1)/2) (n-1+(n-2-k)^2) ≤ G.edgeFinset.card := by
  classical
  by_cases mindeg : ∀ v, 3≤G.degree v
  · have h := link_floor_of_minimum_degree G mindeg
    have bound : (3*n+1)/2≤G.edgeFinset.card := by omega
    exact (min_le_left _ _).trans bound
  · push Not at mindeg
    obtain ⟨r,low⟩ := mindeg
    have reach := two_step_degree_bound G h2 cap r
    by_cases zero : G.degree r=0
    · simp only [zero,zero_mul] at reach
      omega
    by_cases one : G.degree r=1
    · obtain ⟨a,row⟩ := card_eq_one.mp ((G.card_neighborFinset_eq_degree r).trans one)
      have u := leaf_forces_universal G h2 r a row
      have k' := cap a
      have ed := G.degree_le_card_edgeFinset (v:=a)
      have z : n-2-k=0 := by omega
      rw [z]
      simp only [zero_pow (by decide : 2≠0),add_zero]
      exact (min_le_right _ _).trans (by omega)
    · have two : (G.neighborFinset r).card=2 := (G.card_neighborFinset_eq_degree r).trans (by omega)
      obtain ⟨a,b,hab,row⟩ := card_eq_two.mp two
      have adj (z : Fin n) : G.Adj r z ↔ z=a ∨ z=b := by
        rw [←G.mem_neighborFinset,row,mem_insert,mem_singleton]
      exact (min_le_right _ _).trans (degree_two_squared_floor G ht h2 r a b hab adj (cap a) (cap b))

#print axioms leaf_forces_universal
#print axioms nonlinear_saturated_link_floor
end Erdos151.Order67.LinkBounds