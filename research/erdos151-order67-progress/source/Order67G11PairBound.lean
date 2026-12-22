import Order67G11PairBalance

/-! For any triangle-free graph meeting the independence cap, a checked
book bounds the degree-weight sum. Edge and nonedge terms are nonnegative
only after adding the two orientations. -/
namespace Erdos151.Order67.G11.Pair
open Finset SimpleGraph TriangleFloor
open scoped Classical

variable {n s E : Nat} (G : SimpleGraph (Fin n))

private theorem paired (N : Fin n → Finset (Fin n)) (a : Fin n → Fin n → Int)
    (flip : ∀ x y, y ∈ N x → x ∈ N y)
    (pos : ∀ x y, y ∈ N x → 0 ≤ a x y + a y x) :
    0 ≤ ∑ x, ∑ y ∈ N x, a x y := by
  have eq : (∑ x, ∑ y ∈ N x, a y x) = ∑ x, ∑ y ∈ N x, a x y := by
    have sub (x) : N x = univ.filter (fun y => x ∈ N y) := by
      ext y
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨flip x y,flip y x⟩
    calc
      _ = ∑ x, ∑ y, if x ∈ N y then a y x else 0 := by
        apply sum_congr rfl
        intro x _
        rw [← sum_filter,← sub]
      _ = _ := by
        rw [sum_comm]
        simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
  have h := sum_nonneg (s := univ) fun x _ => sum_nonneg (s := N x) (pos x)
  simp only [sum_add_distrib,eq] at h
  omega

theorem weight_bound (ht : G.CliqueFree 3)
    (cap : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ s+2)
    (edges : G.edgeFinset.card = E)
    {first second : List Nat} (f : Scalar.Covers (Feasible (s+1)) first)
    (g : Scalar.Covers (Feasible s) second)
    {b : Book} {w : Nat → Nat} {target : Nat}
    (ok : (rowProblem s n E first second).verify b w target = true) :
    (∑ v, w (G.degree v)) ≤ target := by
  let p := rowProblem s n E first second
  have valid : p.Valid b w target := Problem.sound ok
  have hi (x) : G.degree x ≤ p.cap := degree_le G ht cap x
  have price (x) : (∑ y ∈ G.neighborFinset x, G.degree y) + p.floor (G.degree x) ≤ E :=
    (one_step G ht cap f x).trans_eq edges
  have lo (x) : p.floor (G.degree x) ≤ p.edges := (Nat.le_add_left _ _).trans (price x)
  let a := fun x y => p.adjacent b (G.degree x) (G.degree y)
  let z := fun x y => p.distant b (G.degree x) (G.degree y) (common G x y)
  have xcost : 0 ≤ ∑ x, ∑ y ∈ G.neighborFinset x, a x y := by
    have sym (x y) : y ∈ G.neighborFinset x → x ∈ G.neighborFinset y := by
      simp only [mem_neighborFinset]; exact Adj.symm
    have pos (x y) (h : y ∈ G.neighborFinset x) : 0 < G.degree x :=
      (G.card_neighborFinset_eq_degree x) ▸ card_pos.mpr ⟨y,h⟩
    exact paired _ _ sym fun x y h =>
      valid.edge _ _ (hi x) (hi y) (lo x) (lo y) (pos x y h) (pos y x (sym x y h))
  have zcost : 0 ≤ ∑ x, ∑ y ∈ far G x, z x y := by
    have sym (x y) : y ∈ far G x → x ∈ far G y := by
      simp only [mem_far]
      exact fun h => ⟨h.1.symm,fun e => h.2 e.symm⟩
    have ce (x y) : common G y x = common G x y := by
      unfold common; rw [inter_comm]
    refine paired _ _ sym ?_
    intro x y h
    have left := child_degree G ht cap y x (sym x y h)
    rw [ce x y] at left
    have c : common G x y ≤ min (G.degree x) (G.degree y) := by
      rw [← G.card_neighborFinset_eq_degree x,← G.card_neighborFinset_eq_degree y]
      exact le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)
    simp only [z,ce x y]
    exact valid.far _ _ _ (hi x) (hi y) (lo x) (lo y) c
      (Nat.lt_succ_of_le left) (Nat.lt_succ_of_le (child_degree G ht cap x y h))
  have localBound (x) :
      (b.scale : Int)*w (G.degree x) + (∑ y ∈ G.neighborFinset x, a x y) +
      (∑ y ∈ far G x, z x y) ≤ b.base + b.slope * G.degree x := by
    have h := other_degrees G x
    have k := two_step G ht cap g x
    rw [edges] at h k
    exact le_trans (add_le_add (add_le_add (valid.point _ (hi x) (lo x)) le_rfl) le_rfl)
      (charge_le G (p := p) b x (card_far G x) h (sum_common G ht x) (price x) k)
  have combined := sum_le_sum (s := univ) fun x _ => localBound x
  simp only [sum_add_distrib,← mul_sum,← Nat.cast_sum,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,G.sum_degrees_eq_twice_card_edges,edges,Nat.cast_mul,Nat.cast_ofNat] at combined
  have budget : b.base*n + b.slope*(2*(E : Int)) < (b.scale : Int)*((target : Int)+1) := valid.budget
  by_contra! bad
  have lt := mul_le_mul_of_nonneg_left (show (target : Int)+1 ≤ ↑(∑ x, w (G.degree x)) by omega)
    (Int.natCast_nonneg b.scale)
  linarith only [combined,xcost,zcost,budget,lt]

#print axioms weight_bound
end Erdos151.Order67.G11.Pair
