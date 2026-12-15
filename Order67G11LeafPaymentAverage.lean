import Order67G11LeafPayment

/-! Average payments using the two available bounds on the debt
to removed vertices. Both estimates survive the leaf adjustment. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Generalisation12.Luna
open scoped Classical

variable {n : Nat} {G : SimpleGraph (Fin n)} {R A : Finset (Fin n)} {k : Nat}

private noncomputable def value (G : SimpleGraph (Fin n)) (marks : Bool) (S : Finset (Fin n))
    (v : Fin n) := if marks then insideMarked G S v + 4*residualBare G S v else residualBare G S v

private theorem part (G : SimpleGraph (Fin n)) (marks : Bool) (S : Finset (Fin n))
    (v : Fin n) :
    value G marks S v + value G marks Sᶜ v = value G marks univ v := by
  have p := contribution_partition G S v
  have b := bare_partition G S v
  unfold contribution at p
  have a : residualBare G univ v = bareDegree G v := rfl
  unfold value
  rw [a,insideMarked_univ]
  cases marks <;> simp only [if_false,if_true,Bool.false_eq_true] <;> omega

private theorem avg_value (hd : ∀ y, G.degree y ≤ 13)
    (low : ∀ y ∈ Rᶜ, bareDegree G y ≤ 5) (ha : A ⊆ live G R)
    (pos : 0 < k) (size : k ≤ A.card) (marks : Bool) :
    let B := if marks then 28 else 5
    let D := if marks then 4*poolShortfall G - poolExcess G else poolShortfall G
    ∃ x ∈ A, B - value G marks R x ≤ (D + B * Rᶜ.card)/k := by
  let B := if marks then 28 else 5
  let D := if marks then 4*poolShortfall G - poolExcess G else poolShortfall G
  let f (y : Fin n) := B - value G marks univ y
  have sum : (∑ y ∈ live G univ, f y) = D := by
    cases marks
    · rfl
    have eq : (∑ y ∈ live G univ, f y) + poolExcess G = 4*poolShortfall G := by
      unfold poolExcess poolShortfall
      rw [← sum_add_distrib,mul_sum]
      refine sum_congr rfl fun y hy => ?_
      have := live_low hd hy
      have := hd y
      have a : residualBare G univ y = bareDegree G y := rfl
      simp only [f,B,value,if_true,insideMarked_univ,a]
      have h := (live_degree hy).trans (insideMarked_mono G (subset_univ _) y)
      rw [insideMarked_univ] at h
      omega
    change _ = 4*poolShortfall G - poolExcess G
    omega
  have swap : (∑ v ∈ A, value G marks Rᶜ v) = ∑ y ∈ Rᶜ, value G marks A y := by
    have e := contribution_exchange G Rᶜ A
    unfold contribution at e
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,insideMarked_cross] at e
    cases marks
    · simp only [value,Bool.false_eq_true,if_false]
      omega
    simp only [value,if_true,sum_add_distrib,← mul_sum]
    rw [insideMarked_cross]
    omega
  obtain ⟨x,hx,top⟩ := exists_max_image A (value G marks R) (card_pos.mp (pos.trans_le size))
  refine ⟨x,hx,(Nat.le_div_iff_mul_le pos).mpr ?_⟩
  calc
    _ ≤ (B-value G marks R x) * A.card := Nat.mul_le_mul_left _ size
    _ = ∑ _v ∈ A, (B-value G marks R x) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ v ∈ A, (f v + value G marks Rᶜ v) := by
      refine sum_le_sum fun v hv => ?_
      have := part G marks R v
      have := top v hv
      unfold f
      omega
    _ ≤ D + B * Rᶜ.card := by
      rw [sum_add_distrib,swap,← sum,mul_comm B,← smul_eq_mul,← sum_const]
      refine Nat.add_le_add (sum_le_sum_of_subset_of_nonneg
        (ha.trans (live_mono G (subset_univ _))) (fun _ _ _ => Nat.zero_le _)) ?_
      refine sum_le_sum fun y hy => ?_
      have h : residualBare G univ y = bareDegree G y := rfl
      have := hd y
      have := low y hy
      apply le_trans (Nat.le_add_right _ _ |>.trans_eq (part G marks A y))
      simp only [value,h,insideMarked_univ,B]
      split <;> omega

theorem leaf_pool_step (hd : ∀ y, G.degree y ≤ 13)
    (sub : quiet G ⊆ R) (low : ∀ y ∈ Rᶜ, bareDegree G y ≤ 5)
    (ha : A ⊆ live G R) (pos : 0 < k) (size : k ≤ A.card) :
    ∃ x ∈ A, 3*residualW G (R.erase x) + leafWidth G R +
      3*poolPrice k (poolShortfall G) (poolExcess G) Rᶜ.card ≤
      3*residualW G R + leafWidth G (R.erase x) := by
  have choose (x : Fin n) (hx : x ∈ A)
      (good : poolPrice k (poolShortfall G) (poolExcess G) Rᶜ.card ≤
        8 + insideMarked G R x + 4 * residualBare G R x) :
      3*residualW G (R.erase x) + leafWidth G R +
        3*poolPrice k (poolShortfall G) (poolExcess G) Rᶜ.card ≤
        3*residualW G R + leafWidth G (R.erase x) := by
    have adj := leafWidth_erase (ha hx) sub
    have step := residualW_step G R (live_subset G R (ha hx))
    rw [induced_partition] at step
    unfold residualBare at *
    omega
  by_cases h : 4*((poolShortfall G+5*Rᶜ.card)/k) ≤
      (4*poolShortfall G-poolExcess G+28*Rᶜ.card)/k
  · obtain ⟨x,hx,ex⟩ := avg_value hd low ha pos size false
    refine ⟨x,hx,choose x hx ?_⟩
    have minD := (live_degree (ha hx)).trans (insideMarked_mono G (live_subset G R) x)
    simp only [Bool.false_eq_true,if_false,value] at ex
    unfold poolPrice
    omega
  obtain ⟨x,hx,ex⟩ := avg_value hd low ha pos size true
  refine ⟨x,hx,choose x hx ?_⟩
  have minD := (live_degree (ha hx)).trans (insideMarked_mono G (live_subset G R) x)
  simp only [if_true,value] at ex
  unfold poolPrice
  omega

#print axioms leaf_pool_step
end Erdos151.Order67.G11Core
