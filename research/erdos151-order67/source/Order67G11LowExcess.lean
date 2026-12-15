import Order67G11LowCheck
import Order67Generalisation12SharedRoot

/-! Sum the excess charges from one physical saturated link. Each
neighbour gets the charge corresponding to its actual degree in that link. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph Generalisation12.Luna LinkBounds G12
open scoped Classical

private theorem secant_nat (R k δ d : Nat) (lo : δ ≤ d) (hi : d ≤ k) (rk : R < k) :
    (R-d)*(k-δ) ≤ (k-d)*(R-δ) := by
  by_cases rd : R ≤ d
  · simp [Nat.sub_eq_zero_of_le rd]
  have h := Nat.mul_le_mul_left (d-δ) (show R-δ ≤ k-δ by omega)
  rw [show k-δ=k-d+(d-δ) by omega] at *
  rw [show R-δ=R-d+(d-δ) by omega] at *
  nlinarith only [h]

private theorem sum_degree_gap {α : Type} [Fintype α] (f : α → Nat) (k : Nat)
    (hk : ∀ x, f x ≤ k) :
    (∑ x, (k-f x)) + ∑ x, f x = Fintype.card α * k := by
  rw [← sum_add_distrib]
  simp only [Nat.sub_add_cancel (hk _),sum_const,card_univ,smul_eq_mul]

theorem low_excess_sum {α : Type} [Fintype α] (f : α → Nat) (h k m b : Nat)
    (card : Fintype.card α = h)
    (lo : ∀ x, (h-2)/k+1 ≤ f x) (hi : ∀ x, f x ≤ k)
    (total : 2*m ≤ ∑ x, f x) :
    (∑ x, (2*b+h-13-f x)) ≤ lowExcess h k m b := by
  let δ := (h-2)/k+1
  let R := 2*b+h-13
  unfold lowExcess
  dsimp only
  split
  · next kd =>
    have e (x : α) : f x = k := le_antisymm (hi x) (kd.trans (lo x))
    simp [e,card]
  split
  · next kr =>
    have hs := sum_degree_gap f R (fun x => (hi x).trans kr)
    rw [card] at hs
    change (∑ x, (R-f x)) ≤ h*R-2*m
    omega
  · next kr =>
    have pos : 0 < k-δ := by dsimp [δ]; omega
    have sec := sum_le_sum (s := univ)
      (fun x _ => secant_nat R k δ (f x) (lo x) (hi x) (Nat.lt_of_not_le kr))
    rw [← sum_mul,← sum_mul] at sec
    refine (Nat.le_div_iff_mul_le pos).mpr (sec.trans (Nat.mul_le_mul_right _ ?_))
    have hs := sum_degree_gap f k hi
    rw [card] at hs
    omega

variable {n s : Nat} {G : SimpleGraph (Fin n)} {y : Fin n}

theorem low_link_excess (X : SharedRoot G y s) (m : Nat)
    (hm : m ≤ X.link.edgeFinset.card) :
    (∑ x, (2*bareDegree G y+(markedNbrs G y).card-13-X.link.degree x)) ≤
      lowExcess (G.degree y-bareDegree G y) X.I.card m (bareDegree G y) := by
  have hi := triangle_free_link_degrees X.F X.tri X.mx
  have kd : X.I.card = X.A.card := by rw [X.image_eq,card_map]
  have h := marked_original_card G y
  have ne := marked_original_ne_one G y
  rw [original_partition,Nat.add_sub_cancel_left,kd]
  refine low_excess_sum (fun x => X.link.degree x) _ X.A.card m (bareDegree G y)
    (Fintype.card_coe (markedNbrs G y)) ?_ ?_ ?_
  · intro x
    rw [← X.iso.degree_eq]
    have reach := two_step_degree_bound X.F (diameter_two_of_maximal X.tri X.sat) hi (X.iso x)
    have small := (X.iso x).isLt
    have pos : 0 < X.A.card := by
      by_contra! zero
      rw [show X.A.card=0 by omega,mul_zero] at reach
      omega
    exact (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  · intro x
    rw [← X.iso.degree_eq]
    exact hi _
  · rw [X.link.sum_degrees_eq_twice_card_edges]
    exact Nat.mul_le_mul_left _ hm

#print axioms low_excess_sum
#print axioms low_link_excess

end Erdos151.Order67.G11
