import Order67Generalisation12DegreeTwoLink
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-! Every vertex in the saturated link reaches the other vertices along paths of length at most two. -/
namespace Erdos151.Order67.LinkBounds
open Finset SimpleGraph
open scoped Classical

theorem two_step_degree_bound {n k : Nat} (G : SimpleGraph (Fin n)) (h2 : DiameterTwo G)
    (hk : ∀ x, G.degree x ≤ k) (r : Fin n) : n-1 ≤ G.degree r*k := by
  classical
  let N := G.neighborFinset r
  let reach (y : Fin n) := insert y ((G.neighborFinset y).erase r)
  have hCover : univ.erase r ⊆ N.biUnion reach := by
    intro x hx
    have xr := ne_of_mem_erase hx
    by_cases rx : G.Adj r x
    · exact mem_biUnion.mpr ⟨x,(G.mem_neighborFinset _ _).mpr rx,mem_insert_self _ _⟩
    · obtain ⟨y,ry,xy⟩ := h2 r x xr.symm rx
      exact mem_biUnion.mpr ⟨y,(G.mem_neighborFinset _ _).mpr ry,mem_insert_of_mem (mem_erase.mpr ⟨xr,(G.mem_neighborFinset _ _).mpr xy.symm⟩)⟩
  have bound (y : Fin n) (hy : y∈N) : (reach y).card≤k := by
    have h := card_insert_le y ((G.neighborFinset y).erase r)
    have yr := (G.mem_neighborFinset _ _).mpr (((G.mem_neighborFinset _ _).mp hy).symm)
    rw [card_erase_of_mem yr,G.card_neighborFinset_eq_degree] at h
    have hp := card_pos.mpr ⟨r,yr⟩
    rw [G.card_neighborFinset_eq_degree] at hp
    have := hk y
    dsimp [reach]
    omega
  have size := (card_le_card hCover).trans (card_biUnion_le.trans (sum_le_sum bound))
  simpa only [card_erase_of_mem (mem_univ r),card_univ,Fintype.card_fin,sum_const,smul_eq_mul,N,G.card_neighborFinset_eq_degree] using size

theorem triangle_free_link_degrees {n k : Nat} (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3)
    (cap : ∀ A : Finset (Fin n), G.IsIndepSet A → A.card≤k) (r : Fin n) : G.degree r ≤ k := by
  simpa using cap (G.neighborFinset r) (by simpa using G.isIndepSet_neighborSet_of_triangleFree ht r)

theorem link_floor_of_minimum_degree {n m : Nat} (G : SimpleGraph (Fin n))
    (hm : ∀ v, m ≤ G.degree v) : n*m ≤ 2*G.edgeFinset.card := by
  have h := sum_le_sum (s:=univ) (f:=fun _ => m) (g:=fun v => G.degree v) (fun v _ => hm v)
  simpa [G.sum_degrees_eq_twice_card_edges] using h

#print axioms two_step_degree_bound
#print axioms triangle_free_link_degrees
#print axioms link_floor_of_minimum_degree
end Erdos151.Order67.LinkBounds