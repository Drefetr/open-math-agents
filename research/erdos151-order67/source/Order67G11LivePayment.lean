import Order67G11PoolData
import Order67G11LivePool
import Order67G11StarWidth

/-! Charge the lost star spokes against one copy of the marked degree
above eight. The same selected vertex pays both estimates. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Generalisation12.Luna
open scoped Classical

variable {n : Nat} {G : SimpleGraph (Fin n)} {R A : Finset (Fin n)} {k : Nat}

private noncomputable def poolValue (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) (x : Fin n) :=
  insideMarked G R x + 4*residualBare G R x

private theorem payment_partition (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) (v : Fin n) :
    poolValue G R v + poolValue G Rᶜ v = G.degree v + 3*bareDegree G v := by
  have p := contribution_partition G R v
  have := bare_partition G R v
  unfold contribution at p
  unfold poolValue
  omega

private theorem bare_sum (G : SimpleGraph (Fin n)) (R A : Finset (Fin n)) :
    (∑ x ∈ A, residualBare G R x) = ∑ y ∈ R, residualBare G A y := by
  have e := contribution_exchange G R A
  unfold contribution at e
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,insideMarked_cross] at e
  omega

private theorem payment_debt (hd : ∀ y, G.degree y ≤ 13)
    (low : ∀ y ∈ Rᶜ, bareDegree G y ≤ 5) (A : Finset (Fin n)) :
    (∑ v ∈ A, poolValue G Rᶜ v) ≤ 28 * Rᶜ.card ∧
    (∑ v ∈ A, residualBare G Rᶜ v) ≤ 5 * Rᶜ.card := by
  constructor
  · have eq : (∑ v ∈ A, poolValue G Rᶜ v) = ∑ y ∈ Rᶜ, poolValue G A y := by
      unfold poolValue
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,insideMarked_cross,bare_sum]
    rw [eq,mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun y hy => by
      have := payment_partition G A y
      have := hd y
      have := low y hy
      omega
  · rw [bare_sum,mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun y hy => by
      have := bare_partition G A y
      have := low y hy
      omega

private theorem payment_budget (hd : ∀ y, G.degree y ≤ 13)
    (ha : A ⊆ live G R) :
    (∑ y ∈ A, (28-(G.degree y+3*bareDegree G y))) ≤ 4*poolShortfall G - poolExcess G := by
  let f (y) := 28-(G.degree y+3*bareDegree G y)
  have le := sum_le_sum_of_subset_of_nonneg (f := f)
    (ha.trans (live_mono G (subset_univ R))) (fun _ _ _ => Nat.zero_le _)
  have eq : (∑ y ∈ live G univ, f y) + poolExcess G = 4*poolShortfall G := by
    unfold poolExcess poolShortfall
    rw [← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun y hy => ?_
    have h := (live_degree hy).trans (insideMarked_mono G (subset_univ _) y)
    rw [insideMarked_univ] at h
    have := hd y
    unfold f
    omega
  exact le.trans_eq (by omega)

theorem pool_step (hd : ∀ y, G.degree y ≤ 13)
    (sub : stars G ⊆ R) (low : ∀ y ∈ Rᶜ, bareDegree G y ≤ 5)
    (ha : A ⊆ live G R) (pos : 0 < k) (size : k ≤ A.card) :
    ∃ x ∈ A, residualW G (R.erase x) + starWidth G R +
      poolPrice k (poolShortfall G) (poolExcess G) Rᶜ.card ≤
      residualW G R + starWidth G (R.erase x) := by
  obtain ⟨x,hx,top⟩ := exists_max_image A (poolValue G R) (card_pos.mp (pos.trans_le size))
  have debt := payment_debt hd low A
  have total : 28-poolValue G R x ≤ (4*poolShortfall G-poolExcess G+28*Rᶜ.card)/k := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    calc
      _ ≤ (28-poolValue G R x) * A.card := Nat.mul_le_mul_left _ size
      _ = ∑ _v ∈ A, (28-poolValue G R x) := by rw [sum_const,smul_eq_mul,mul_comm]
      _ ≤ ∑ v ∈ A, (28-(G.degree v+3*bareDegree G v) + poolValue G Rᶜ v) := by
        exact sum_le_sum fun v hv => by
          have := payment_partition G R v
          have := top v hv
          omega
      _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add (payment_budget hd ha) debt.1
  obtain ⟨z,hz,best⟩ := exists_max_image A (residualBare G R) (card_pos.mp (pos.trans_le size))
  have bare : 5-residualBare G R z ≤ (poolShortfall G+5*Rᶜ.card)/k := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    calc
      _ ≤ (5-residualBare G R z) * A.card := Nat.mul_le_mul_left _ size
      _ = ∑ _v ∈ A, (5-residualBare G R z) := by rw [sum_const,smul_eq_mul,mul_comm]
      _ ≤ ∑ v ∈ A, (5-bareDegree G v + residualBare G Rᶜ v) := by
        exact sum_le_sum fun v hv => by
          have := bare_partition G R v
          have := best v hv
          omega
      _ ≤ _ := by
        rw [sum_add_distrib]
        exact Nat.add_le_add (sum_le_sum_of_subset_of_nonneg
          (ha.trans (live_mono G (subset_univ R))) (fun _ _ _ => Nat.zero_le _)) debt.2
  have compare := top z hz
  have dz := (live_degree (ha hz)).trans (insideMarked_mono G (live_subset G R) z)
  have adj := starWidth_erase (ha hx) sub
  have step := residualW_step G R (live_subset G R (ha hx))
  rw [induced_partition] at step
  unfold residualBare at *
  unfold poolValue at total compare
  unfold residualBare at total compare
  refine ⟨x,hx,?_⟩
  unfold poolPrice
  omega

#print axioms pool_step
end Erdos151.Order67.G11Core
