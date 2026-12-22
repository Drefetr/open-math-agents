import Order67G11PairTable
import Order67Generalisation12EIdentity

/-! When the colouring domain loses only low vertices, charge the
loss in each degree weight only to edges joining a removed vertex to
a high vertex. All bare degrees retain the labels of the original graph. -/
namespace Erdos151.Order67.G11.Pair
open Finset SimpleGraph G12
open scoped Classical

def Shape.step : Shape → Nat
  | .count => 0
  | .odd => 2
  | .square => 5
  | .triangle => 3

private theorem increment (k : Shape) {i : Nat} (hi : i < 13) :
    k.weight (i+1) ≤ k.weight i + k.step := by
  have all : ∀ j ∈ List.range 13, k.weight (j+1) ≤ k.weight j + k.step := by
    cases k <;> decide +kernel
  exact all i (List.mem_range.mpr hi)

theorem loss (k : Shape) {i a : Nat} (hi : i+a ≤ 13) :
    k.weight (i+a) ≤ k.weight i + k.step*a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← Nat.add_assoc,Nat.mul_succ,← Nat.add_assoc]
    exact (increment k hi).trans (Nat.add_le_add_right (ih (by omega)) _)

variable {n : Nat} (G : SimpleGraph (Fin n)) (R : Finset (Fin n))

noncomputable def total (k : Shape) := ∑ v ∈ highSet G, k.weight (bareDegree G v)

noncomputable def removed := ∑ v ∈ univ \ R, highBareContacts G v

theorem loss_sum (hsub : highSet G ⊆ R) (hb : ∀ v, bareDegree G v ≤ 13)
    (k : Shape) :
    total G k ≤ (∑ v ∈ R, k.weight (bareContacts G R v)) + k.step * removed G R := by
  have pay (v) (_hv : v ∈ highSet G) :
      k.weight (bareDegree G v) ≤
        k.weight (bareContacts G R v) + k.step * bareContacts G (univ \ R) v := by
    have eq := bareContacts_partition (G := G) (I := univ) (H := R) v
    rw [univ_inter,add_comm] at eq
    change _ = bareDegree G v at eq
    rw [← eq]
    exact loss k (eq.trans_le (hb v))
  have sum := sum_le_sum pay
  rw [sum_add_distrib,← mul_sum,sum_bareContacts_comm] at sum
  exact sum.trans (Nat.add_le_add_right (sum_le_sum_of_subset hsub) _)

variable {J : SimpleGraph R}

theorem degree_inherit (kept : ∀ x y : R, Bare G x.val y.val → J.Adj x y) (x : R) :
    bareContacts G R x.val ≤ J.degree x := by
  let e : R ↪ Fin n := Function.Embedding.subtype _
  have sub : R.filter (Bare G x.val) ⊆ (J.neighborFinset x).map e := by
    intro y h
    obtain ⟨hy,a⟩ := mem_filter.mp h
    exact mem_map.mpr ⟨⟨y,hy⟩,(J.mem_neighborFinset _ _).mpr (kept _ _ a),rfl⟩
  exact (card_le_card sub).trans_eq ((card_map _).trans (J.card_neighborFinset_eq_degree x))

#print axioms loss_sum
#print axioms degree_inherit
end Erdos151.Order67.G11.Pair
