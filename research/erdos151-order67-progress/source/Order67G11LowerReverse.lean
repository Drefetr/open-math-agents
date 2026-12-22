import Order67G11LowerLinks

/-!
Reverse the clipped contact estimate using only bare contacts in the
transfer. The full marked allowance is kept in the forward estimate.
-/
namespace Erdos151.Order67.G11.LowerLinks.Reverse

open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) (H L : Finset (Fin n))
    (U : Fin n → Fin n → ℕ)

noncomputable abbrev outside (v : Fin n) :=
  univ.filter fun x => x ≠ v ∧ ¬G.Adj v x

noncomputable abbrev contacts (v x : Fin n) :=
  ((G.neighborFinset v).filter (Bare G x)).card

noncomputable def reserve (v : Fin n) :=
  ∑ x ∈ outside G v ∩ H, (4 - 2 * contacts G v x)

noncomputable def demand (x : Fin n) :=
  ∑ v ∈ outside G x ∩ L, (4 - 2 * contacts G v x)

private theorem sum_mono (S : Finset (Fin n)) {a b : Fin n → ℕ}
    (h : ∀ i ∈ S, a i ≤ b i) : ∑ i ∈ S, a i ≤ ∑ i ∈ S, b i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact Nat.add_le_add (h _ (mem_insert_self _ _))
      (ih fun j hj => h _ (mem_insert_of_mem hj))

private theorem twice (S : Finset (Fin n)) (f : Fin n → ℕ) :
    (∑ i ∈ S, 2 * f i) = 2 * ∑ i ∈ S, f i := by
  simp only [two_mul,sum_add_distrib]

private theorem four (S : Finset (Fin n)) : (∑ _i ∈ S, 4 : ℕ) = 4*S.card := by
  rw [sum_const,smul_eq_mul,Nat.mul_comm]

/-- Send the unused part of four units measured against bare contacts
alone. The right side charges U once over all outsiders. -/
theorem forward (v : Fin n) {ell : ℕ}
    (floor : ell ≤ ∑ x ∈ outside G v, min 4 (2 * contacts G v x + U v x)) :
    ell + reserve G H v ≤
      4 * (outside G v ∩ H).card +
      2 * (∑ x ∈ outside G v \ H, contacts G v x) +
      ∑ x ∈ outside G v, U v x := by
  let A := outside G v ∩ H
  let B := outside G v \ H
  let c (x) := min 4 (2 * contacts G v x + U v x)
  have atA : (∑ x ∈ A, c x) + reserve G H v ≤
      4 * A.card + ∑ x ∈ A, U v x := by
    unfold reserve
    rw [← four, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_mono
    intro x _
    unfold c
    omega
  have atB : (∑ x ∈ B, c x) ≤ 2 * (∑ x ∈ B, contacts G v x) + ∑ x ∈ B, U v x := by
    rw [← twice, ← sum_add_distrib]
    exact sum_mono B fun _ _ => min_le_right _ _
  have split (f : Fin n → ℕ) :
      (∑ x ∈ B, f x) + (∑ x ∈ A, f x) = ∑ x ∈ outside G v, f x := by
    have eq : outside G v \ A = B := by ext; simp [A,B]
    rw [← eq, sum_sdiff (show A ⊆ outside G v from inter_subset_left)]
  have s1 := split c
  have s2 := split (U v)
  change ell ≤ ∑ x ∈ outside G v, c x at floor
  change _ ≤ 4 * A.card + 2 * (∑ x ∈ B, contacts G v x) + _
  omega

theorem exchange :
    (∑ v ∈ L, reserve G H v) = ∑ x ∈ H, demand G L x := by
  have eq (A : Finset (Fin n)) (v : Fin n) :
      outside G v ∩ A = A.filter (fun x => x ≠ v ∧ ¬G.Adj v x) := by
    ext; simp [outside,and_comm]
  simp only [reserve,demand,eq,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro v _
  simp only [ne_comm (a:=x),adj_comm]

/-- The reverse count uses ambient degrees at bare neighbours of x.
No marked contact is added at the receiving endpoint. -/
theorem backward (dis : Disjoint H L) (x : Fin n) :
    4 * (outside G x ∩ L).card ≤ demand G L x +
      2 * ∑ y ∈ univ.filter (Bare G x), (G.degree y - (H.filter (Bare G y)).card) := by
  let R := outside G x ∩ L
  let N := univ.filter (Bare G x)
  have bound : 4 * R.card ≤ demand G L x + 2 * ∑ v ∈ R, contacts G v x := by
    unfold demand
    rw [← four, ← twice, ← sum_add_distrib]
    exact sum_mono R fun v _ => by omega
  have flip : (∑ v ∈ R, contacts G v x) =
      ∑ y ∈ N, (R.filter (G.Adj y)).card := by
    have eq (v : Fin n) :
        (G.neighborFinset v).filter (Bare G x) = N.filter (fun y => G.Adj y v) := by
      ext y
      simp [N,adj_comm,and_comm]
    simp only [contacts,eq,card_filter]
    exact sum_comm
  rw [flip] at bound
  refine bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (sum_mono N ?_)) _)
  intro y _
  have sub : H.filter (Bare G y) ⊆ G.neighborFinset y := by
    intro v hv
    exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hv).2.1
  rw [← G.card_neighborFinset_eq_degree, ← card_sdiff_of_subset sub]
  apply card_le_card
  intro v hv
  obtain ⟨m,yv⟩ := mem_filter.mp hv
  exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr yv, fun h =>
    disjoint_left.mp dis (mem_filter.mp h).1 (mem_inter.mp m).2⟩

#print axioms forward
#print axioms exchange
#print axioms backward
end Erdos151.Order67.G11.LowerLinks.Reverse
