import Order67G11SmallLinks

/-! Count two-step walks by their middle vertex. The secant between
degrees three and k bounds the second degree moment. -/
namespace Erdos151.Order67.G11.TwentyFour
open Finset SimpleGraph
open scoped Classical

private theorem reach_sum {n : Nat} (G : SimpleGraph (Fin n)) (h2 : LinkBounds.DiameterTwo G)
    (r : Fin n) : n - 1 ≤ ∑ y ∈ G.neighborFinset r, G.degree y := by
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
  have bound (y : Fin n) (hy : y∈N) : (reach y).card ≤ G.degree y := by
    have h := card_insert_le y ((G.neighborFinset y).erase r)
    have yr := (G.mem_neighborFinset _ _).mpr (((G.mem_neighborFinset _ _).mp hy).symm)
    rw [card_erase_of_mem yr,G.card_neighborFinset_eq_degree] at h
    have hp := card_pos.mpr ⟨r,yr⟩
    rw [G.card_neighborFinset_eq_degree] at hp
    dsimp [reach]
    omega
  have size := (card_le_card hCover).trans (card_biUnion_le.trans (sum_le_sum bound))
  simpa only [card_erase_of_mem (mem_univ r),card_univ,Fintype.card_fin,sum_const,smul_eq_mul,N,G.card_neighborFinset_eq_degree] using size


private theorem exchange {n : Nat} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (f : Fin n → Nat) :
    (∑ x ∈ A, ∑ y ∈ G.neighborFinset x, f y) =
      ∑ y, (A.filter (G.Adj y)).card * f y := by
  have eq (x) : G.neighborFinset x = univ.filter (G.Adj x) := by ext; simp
  simp_rw [eq,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp_rw [show ∀ x, G.Adj x y ↔ G.Adj y x from fun x => ⟨Adj.symm,Adj.symm⟩]
  rw [← sum_filter,sum_const,smul_eq_mul]

theorem moment {n k : Nat} (G : SimpleGraph (Fin n)) (h2 : LinkBounds.DiameterTwo G)
    (cap : ∀ v, G.degree v ≤ k) (minimum : ∀ v, 3 ≤ G.degree v) :
    n*(n-1+3*k) ≤ 2*G.edgeFinset.card*(k+3) := by
  have lower := sum_le_sum (s := univ) (fun v _ => reach_sum G h2 v)
  have eq (x) : (univ.filter (G.Adj x)).card = G.degree x := by
    rw [show univ.filter (G.Adj x) = G.neighborFinset x by ext; simp,
      card_neighborFinset_eq_degree]
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,exchange] at lower
  simp_rw [eq] at lower
  have row (v) : G.degree v * G.degree v + 3*k ≤ G.degree v * (k+3) := by
    nlinarith [cap v,minimum v]
  have upper := sum_le_sum (s:=univ) (fun v _ => row v)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,←sum_mul,
    G.sum_degrees_eq_twice_card_edges] at upper
  rw [mul_add]
  exact (Nat.add_le_add_right lower _).trans upper

theorem three_times {n : Nat} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (ind : G.IsIndepSet A) (minimum : ∀ v, 3 ≤ G.degree v) :
    3*A.card ≤ G.edgeFinset.card := by
  have eq := exchange G A (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one,card_neighborFinset_eq_degree] at eq
  have out : (∑ y, (A.filter (G.Adj y)).card) ≤ ∑ y ∈ univ \ A, G.degree y := by
    rw [← sum_sdiff (subset_univ A)]
    have zero : ∑ y ∈ A, (A.filter (G.Adj y)).card = 0 := by
      refine sum_eq_zero fun y hy => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
      intro x hx
      obtain ⟨xa,e⟩ := mem_filter.mp hx
      exact ind hy xa e.ne e
    rw [zero,add_zero]
    refine sum_le_sum fun y _ => ?_
    rw [← G.card_neighborFinset_eq_degree]
    exact card_le_card fun x hx => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2
  have total := sum_sdiff (subset_univ A) (f := fun v => G.degree v)
  rw [G.sum_degrees_eq_twice_card_edges] at total
  have front := sum_le_sum (s := A) (fun v _ => minimum v)
  rw [sum_const,smul_eq_mul] at front
  omega

#print axioms moment
#print axioms three_times
end Erdos151.Order67.G11.TwentyFour
