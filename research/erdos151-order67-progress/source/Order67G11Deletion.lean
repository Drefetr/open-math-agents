import Order67Generalisation12AggregateLuna
import Order67G11Check

/-! Selected incidences and weighted deletion, with a common retained family for every weight. -/
namespace Erdos151.Order67.Generalisation12.Luna
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Number of roots retaining a given vertex. -/
def received (I : V → Finset V) (x : V) : Nat :=
  (univ.filter fun v => x ∈ I v).card

theorem sum_selected (I : V → Finset V) (f : V → Int) :
    (∑ v, ∑ x ∈ I v, f x) = ∑ x, (received I x : Int) * f x := by
  have eq (v : V) : I v = univ.filter fun x => x ∈ I v := by ext; simp
  calc
    _ = ∑ v, ∑ x, if x ∈ I v then f x else 0 := by
      apply sum_congr rfl
      intro v _
      rw [← sum_filter, ← eq]
    _ = ∑ x, ∑ v, if x ∈ I v then f x else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      rfl

theorem sum_received (I : V → Finset V) :
    (∑ v, (I v).card : Int) = ∑ x, (received I x : Int) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_selected I (fun _ => 1)

variable (L : LabelledGraph V) [DecidableRel L.graph.Adj] [DecidableRel L.forbidden.Adj]

theorem received_le (I : V → Finset V) (mark : ∀ v x, x ∈ I v → (markedGraph L).Adj v x)
    (x : V) : received I x ≤ markedDegree L x := by
  rw [markedDegree_eq_markedGraph_degree, ← card_neighborFinset_eq_degree]
  apply card_le_card
  intro v hv
  exact (mem_neighborFinset _ _ _).mpr (mark v x (mem_filter.mp hv).2).symm

theorem sum_deficit (u : Nat) :
    (∑ v, scaledDegreeDeficit 100 u L v) = 2 * scaledPotential 100 u L := by
  let M := markedGraph L
  have h₁ : (∑ v : V, L.graph.degree v : Int) = 2 * (L.graph.edgeFinset.card : Int) := by
    exact_mod_cast L.graph.sum_degrees_eq_twice_card_edges
  have h₂ : (∑ v : V, M.degree v : Int) = 2 * (M.edgeFinset.card : Int) := by
    exact_mod_cast M.sum_degrees_eq_twice_card_edges
  have he (v : V) : markedDegree L v = M.degree v := markedDegree_eq_markedGraph_degree L v
  simp only [scaledDegreeDeficit,he,sum_sub_distrib,← mul_sum,h₁,h₂,scaledPotential]
  dsimp only [M]
  ring

set_option maxHeartbeats 1200000 in
theorem sum_deletionTerm (u : Nat) (hu : u ≤ 100)
    (I : V → Finset V) (mark : ∀ v x, x ∈ I v → (markedGraph L).Adj v x)
    (w : V → Nat)
    (hw : ∀ v, (L.graph.induce ((L.graph.neighborFinset v \ I v : Finset V) : Set V)).edgeFinset.card ≤ w v)
    (floor : V → Int)
    (hf : ∀ v, floor v ≤ scaledPotential 100 u
      (induceLabelled L (rootDeletionVertices L.graph v (I v)))) :
    0 ≤ ∑ v, deletionTerm (Fintype.card V) (L.graph.degree v) (markedDegree L v)
      (I v).card (w v) (received I v) u (floor v) := by
  let D := scaledDegreeDeficit 100 u L
  let P := scaledPotential 100 u L
  let z : Int := 100 - u
  have localBound (v : V) :
      0 ≤ P - (∑ x ∈ L.graph.neighborFinset v, D x) +
        (∑ x ∈ I v, D x) - floor v + z * ((w v : Int) - (I v).card) := by
    have eq := weighted_root_deletion_identity_all_neighbors L 100 u hu v (I v)
      (fun x hx => (L.graph.mem_neighborFinset _ _).mpr (mark v x hx).1) (mark v)
    have ht := mul_le_mul_of_nonneg_left
      (Int.ofNat_le.mpr (hw v)) (show 0 ≤ z by dsimp [z]; omega)
    dsimp only at eq
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.cast_sub hu, Nat.cast_ofNat] at eq
    dsimp only [D,P,z] at *
    linarith only [eq, ht, hf v]
  have hs := sum_nonneg (s := (univ : Finset V)) (fun v _ => localBound v)
  have hD : (∑ v, D v) = 2 * P := sum_deficit L u
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul, sum_neighbor_deficit_eq_degree_weighted_sum,
    sum_selected] at hs
  have eq (v : V) : deletionTerm (Fintype.card V) (L.graph.degree v) (markedDegree L v)
      (I v).card (w v) (received I v) u (floor v) =
      (Fintype.card V : Int) * D v - 2 * ((L.graph.degree v : Int) * D v) +
        2 * ((received I v : Int) * D v) - 2 * floor v +
        2 * (z * ((w v : Int) - (I v).card)) := by
    simp only [D,scaledDegreeDeficit,z,deletionTerm,Nat.cast_ofNat]
    ring
  simp_rw [eq]
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,← mul_sum,← mul_sum,← mul_sum,← mul_sum,hD]
  linarith only [hs]

#print axioms sum_deletionTerm
#print axioms sum_received
#print axioms received_le
end
end Erdos151.Order67.Generalisation12.Luna
