import Order67ResidualRootBudget

/-! Walker's triple count for a graph and its complement. -/
namespace Erdos151.Order67

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

private def distinctTriple (x y z : V) : Nat :=
  if x ≠ y ∧ x ≠ z ∧ y ≠ z then 1 else 0

private def triangleIndicator (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) : Nat :=
  if G.Adj x y ∧ G.Adj x z ∧ G.Adj y z then 1 else 0

private def mixedIndicator (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) : Nat :=
  if G.Adj x y ∧ Gᶜ.Adj x z then 1 else 0

omit [Fintype V] in
private theorem triple_indicator_identity (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) :
    distinctTriple x y z = triangleIndicator G x y z + triangleIndicator Gᶜ x y z +
      mixedIndicator G x y z + mixedIndicator G y z x + mixedIndicator G z x y := by
  by_cases hxy : x = y
  · subst y
    simp [distinctTriple, triangleIndicator, mixedIndicator, compl_adj, G.adj_comm]
    tauto
  by_cases hxz : x = z
  · subst z
    simp [distinctTriple, triangleIndicator, mixedIndicator, compl_adj, G.adj_comm]
    tauto
  by_cases hyz : y = z
  · subst z
    simp [distinctTriple, triangleIndicator, mixedIndicator, compl_adj, G.adj_comm]
    tauto
  by_cases h₁ : G.Adj x y <;> by_cases h₂ : G.Adj x z <;> by_cases h₃ : G.Adj y z <;>
    simp [distinctTriple, triangleIndicator, mixedIndicator, compl_adj, G.adj_comm y x,
      G.adj_comm z x, G.adj_comm z y, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hyz, h₁, h₂, h₃]

private theorem sum_distinct_triples :
    (∑ x : V, ∑ y : V, ∑ z : V, distinctTriple x y z) =
      Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) := by
  have hRow (x y : V) :
      (∑ z : V, distinctTriple x y z) = if x = y then 0 else Fintype.card V - 2 := by
    by_cases hxy : x = y
    · simp [distinctTriple, hxy]
    · have hSet :
          univ.filter (fun z : V => x ≠ z ∧ y ≠ z) = (univ.erase x).erase y := by
        ext z
        simp [ne_comm, and_comm]
      have hy : y ∈ (univ : Finset V).erase x := by simp [Ne.symm hxy]
      simp only [distinctTriple, hxy, ne_eq, not_false_eq_true, true_and, if_false]
      rw [← sum_filter, hSet, sum_const, smul_eq_mul, mul_one, card_erase_of_mem hy,
        card_erase_of_mem (mem_univ x), card_univ]
      omega
  have hCol (x : V) :
      (∑ y : V, if x = y then (0 : Nat) else Fintype.card V - 2) =
        (Fintype.card V - 1) * (Fintype.card V - 2) := by
    have hSet : univ.filter (fun y : V => ¬ x = y) = univ.erase x := by
      ext y
      simp [ne_comm]
    rw [sum_ite, hSet]
    simp
  simp_rw [hRow, hCol]
  rw [sum_const, smul_eq_mul, card_univ, Nat.mul_assoc]

private theorem sum_triangles_at (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (∑ y : V, ∑ z : V, triangleIndicator G x y z) =
      2 * (G.induce (G.neighborFinset x : Set V)).edgeFinset.card := by
  let N := G.neighborFinset x
  have hRow (y : V) :
      (∑ z : V, triangleIndicator G x y z) = if G.Adj x y then (N.filter (G.Adj y)).card else 0 := by
    by_cases hy : G.Adj x y
    · have hSet : univ.filter (fun z : V => G.Adj x z ∧ G.Adj y z) = N.filter (G.Adj y) := by
        ext z
        simp [N]
      simp only [triangleIndicator, hy, true_and, if_true]
      rw [← sum_filter, hSet, sum_const, smul_eq_mul, mul_one]
    · simp [triangleIndicator, hy]
  have hN : univ.filter (G.Adj x) = N := by ext y; simp [N]
  simp_rw [hRow]
  rw [← sum_filter, hN, residue_internal_degree_sum]

private theorem sum_mixed_at (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (∑ y : V, ∑ z : V, mixedIndicator G x y z) = G.degree x * Gᶜ.degree x := by
  have hRow (y : V) :
      (∑ z : V, mixedIndicator G x y z) = if G.Adj x y then Gᶜ.degree x else 0 := by
    by_cases hy : G.Adj x y
    · have hN : univ.filter (Gᶜ.Adj x) = Gᶜ.neighborFinset x := by ext z; simp
      simp only [mixedIndicator, hy, true_and, if_true]
      rw [← sum_filter, hN, sum_const, smul_eq_mul, mul_one, Gᶜ.card_neighborFinset_eq_degree]
    · simp [mixedIndicator, hy]
  have hN : univ.filter (G.Adj x) = G.neighborFinset x := by ext y; simp
  simp_rw [hRow]
  rw [← sum_filter, hN, sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree]

omit [DecidableEq V] in
private theorem triple_sum_cycle (f : V → V → V → Nat) :
    (∑ x : V, ∑ y : V, ∑ z : V, f y z x) = ∑ x : V, ∑ y : V, ∑ z : V, f x y z := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Every triangle contributes to the link edge counts at its three vertices. -/
theorem three_dvd_sum_neighbor_edge_counts {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    3 ∣ ∑ x : Fin n, (G.induce (G.neighborFinset x : Set (Fin n))).edgeFinset.card := by
  let first (x y z : Fin n) := if x.val < y.val ∧ x.val < z.val then triangleIndicator G x y z else 0
  have hStep (x y z : Fin n) : triangleIndicator G x y z = first x y z + first y z x + first z x y := by
    by_cases h : G.Adj x y ∧ G.Adj x z ∧ G.Adj y z
    · obtain ⟨hxy, hxz, hyz⟩ := h
      have hxy' : x.val ≠ y.val := fun h => G.irrefl ((Fin.ext h).symm ▸ hxy)
      have hxz' : x.val ≠ z.val := fun h => G.irrefl ((Fin.ext h).symm ▸ hxz)
      have hyz' : y.val ≠ z.val := fun h => G.irrefl ((Fin.ext h).symm ▸ hyz)
      by_cases hx : x.val < y.val ∧ x.val < z.val <;>
        by_cases hy : y.val < z.val ∧ y.val < x.val <;>
        by_cases hz : z.val < x.val ∧ z.val < y.val <;>
        simp only [first, triangleIndicator, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm,
          hx, hy, hz, and_true, if_true, if_false] <;>
        omega
    · simp only [first, triangleIndicator, G.adj_comm y x, G.adj_comm z y, G.adj_comm z x,
        and_comm, and_left_comm, and_assoc, h, if_false, ite_self, Nat.add_zero]
  have hSum := congrArg (fun f : Fin n → Fin n → Fin n → Nat => ∑ x, ∑ y, ∑ z, f x y z)
    (funext fun x => funext fun y => funext fun z => hStep x y z)
  simp only [sum_triangles_at, ← mul_sum, sum_add_distrib] at hSum
  rw [triple_sum_cycle first, triple_sum_cycle (fun x y z => first y z x), triple_sum_cycle first] at hSum
  refine ⟨(∑ x : Fin n, (G.induce (G.neighborFinset x : Set (Fin n))).edgeFinset.card) / 3, ?_⟩
  omega

/-- At an ordered triple of distinct vertices, the three edges are
monochromatic or have a unique ordinary-to-complement transition. -/
theorem walker_triangle_and_contact_identity (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ x : V, (2 * (G.induce (G.neighborFinset x : Set V)).edgeFinset.card +
        2 * (Gᶜ.induce (Gᶜ.neighborFinset x : Set V)).edgeFinset.card +
        3 * (G.degree x * Gᶜ.degree x))) =
      Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) := by
  have hOtherCycle :
      (∑ x : V, ∑ y : V, ∑ z : V, mixedIndicator G z x y) =
        ∑ x : V, ∑ y : V, ∑ z : V, mixedIndicator G x y z :=
    (triple_sum_cycle (fun x y z => mixedIndicator G y z x)).trans (triple_sum_cycle (mixedIndicator G))
  have h := sum_distinct_triples (V := V)
  simp_rw [triple_indicator_identity G, sum_add_distrib] at h
  rw [triple_sum_cycle (mixedIndicator G), hOtherCycle] at h
  simp only [sum_triangles_at, sum_mixed_at, ← mul_sum] at h
  simp only [sum_add_distrib, ← mul_sum]
  omega

end Erdos151.Order67
