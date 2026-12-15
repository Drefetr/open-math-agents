import Order67G11Deletion

/-! Soundness of the dual comparison. The only inputs besides the finite
check are the two counts, the contact and deletion sums, and conservation
of the total number of selected incidences. -/

namespace Erdos151.Order67.G11
open Finset Generalisation12.Luna

variable {p : Table} {a : Dual} {H D s n j d b k m w y : Nat}

/-- The two endpoints dominate every intermediate value of the received count. -/
theorem score_le (scan : scanDual p a D s n j = true)
    (hd : d ≤ s) (hb : b ≤ d) (hD : b ≤ D) (hk : k ≤ d-b) (hy : y ≤ d-b)
    (cut : 9 ≤ d-b → 4 ≤ k) (profile : G12.linkProfile (d-b) k = some (m,w)) (hq : p.supports (n-1-d+k) = true) :
    score p a s n d b k m y ≤ rhs a j d b := by
  obtain ⟨lo,hi⟩ := endpoints scan hd hb hD hk cut profile hq
  let slope := 2 * (a.deletion : Int) * (100*(d : Int) - p.j*Int.ofNat (d-b)) - a.balance
  have affine (i : Nat) : score p a s n d b k m i =
      score p a s n d b k m 0 + (i : Int) * slope := by
    simp only [score,deletionTerm,slope,Nat.cast_zero,Int.ofNat_eq_natCast]
    ring
  rw [affine y]
  rcases le_total 0 slope with pos|neg
  · rw [affine (d-b)] at hi
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hy) pos) _).trans hi
  · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by omega) neg)).trans lo

set_option maxHeartbeats 1800000 in
theorem population_bound (d b k m y : Fin n → Nat) (P : Int)
    (high : (univ.filter fun v => 6 ≤ b v).card ≤ H)
    (core : 15 * (a.core : Int) ≤
      ((univ.filter fun v => 8 ≤ d v - b v).card : Int) * a.core)
    (charge : 0 ≤ ∑ v, chargeBound s n (d v) (b v) (m v))
    (balance : (∑ v, (k v : Int)) = ∑ v, (y v : Int))
    (del : 0 ≤ ∑ v, deletionTerm n (d v) (d v-b v) (k v) (tailBound (d v-b v) (k v))
      (y v) p.j (p.price (n-1-d v+k v)))
    (degree : (∑ v, (100*(d v : Int) - j*Int.ofNat (d v-b v))) = 2*P)
    (scores : ∀ v, score p a s n (d v) (b v) (k v) (m v) (y v) ≤ rhs a j (d v) (b v)) :
    total a H n ≤ 2 * a.scale * P := by
  have h := sum_le_sum (s := (univ : Finset (Fin n))) fun v _ => scores v
  unfold score rhs at h
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_filter,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  have hH := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr high) (Int.natCast_nonneg a.high)
  have hC := mul_nonneg (Int.natCast_nonneg a.charge) charge
  have hD := mul_nonneg (Int.natCast_nonneg a.deletion) del
  simp only [sum_sub_distrib,← mul_sum] at degree
  rw [degree,balance,sub_self,mul_zero,add_zero] at h
  unfold total
  linarith only [h,core,hH,hC,hD]

theorem checkTotal_sound {goal : Option Nat} {P : Int}
    (ok : checkTotal a H n goal = true) (bound : total a H n ≤ 2 * a.scale * P) :
    ∃ r : Nat, goal = some r ∧ (r : Int) ≤ P := by
  cases goal with
  | none =>
    simp only [checkTotal,decide_eq_true_eq] at ok
    rw [ok.1] at bound
    simp only [Nat.cast_zero,mul_zero,zero_mul] at bound
    exact (not_lt.mpr bound ok.2).elim
  | some r =>
    refine ⟨r,rfl,?_⟩
    simp only [checkTotal,decide_eq_true_eq] at ok
    by_contra! h
    have bad := mul_le_mul_of_nonneg_left (by omega : P ≤ (r : Int)-1)
      (show (0 : Int) ≤ 2 * a.scale by omega)
    exact (not_lt.mpr (bound.trans bad)) ok

#print axioms score_le
#print axioms population_bound
#print axioms checkTotal_sound
end Erdos151.Order67.G11
