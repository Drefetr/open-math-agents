import Order67G11TripleSlack

/-! Combine the two directions of each bare edge, including the
allowance for the high endpoint at all its low outsiders. -/
namespace Erdos151.Order67.G11.Triple
open Finset SimpleGraph G12 Generalisation12.Luna Erdos151.Order67.G11.Pure
open scoped Classical
local notation "V" => Fin 67

variable {rho : Nat} (G : SimpleGraph V) (A : Finset V) (L : Band.System) (R : Rebate)

theorem paired_sum (ok : Triple.checkPairs L R rho = true) (hd : ∀ y, G.degree y ≤ 13) :
    (∑ v, ∑ y ∈ univ.filter (Bare G v),
      Band.rateOwed L (flag A v) (paidRate G A L v) (bareDegree G v)
        (bareDegree G y) (highBareContacts G y)) +
    (∑ v, ∑ y ∈ univ.filter (Bare G v),
      Int.ofNat (2*rebate G R v*(G.degree y-highBareContacts G y))) ≤
    ∑ v, ∑ y ∈ univ.filter (Bare G v), Band.price (paidRate G A L v) (bareDegree G y) := by
  let u v y := Pure.owed L (flag A v) (paidRate G A L v) (rebate G R v) (bareDegree G v)
    (bareDegree G y) (highBareContacts G y) (G.degree y)
  let w v y := Band.price (paidRate G A L v) (bareDegree G y)
  have hb (v : V) : bareDegree G v ≤ G.degree v := by rw [original_partition]; omega
  have atPair (v y) : u v y + u y v ≤ w v y + w y v :=
    Triple.pair_le ok (flag A v) (flag A y) (hd v) (hb v) (highBareContacts_le G v)
      (hd y) (hb y) (highBareContacts_le G y)
  have sum := sum_le_sum (s := univ) (fun v _ =>
    sum_le_sum (s := univ.filter (Bare G v)) (fun y _ => atPair v y))
  simp only [sum_add_distrib] at sum
  rw [← sum_bare_exchange G u, ← sum_bare_exchange G w] at sum
  simp only [u,w,Pure.owed,sum_add_distrib] at sum
  omega

#print axioms paired_sum
end Erdos151.Order67.G11.Triple
