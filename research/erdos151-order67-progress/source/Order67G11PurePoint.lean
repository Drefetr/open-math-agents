import Order67G11PureCheck
import Order67G11PureSlack
import Order67G11BandPoint

/-! The local price of a root. Unused clipping on high outsiders is
counted explicitly, so it can be reassigned to the pure high vertices
after summing. -/
namespace Erdos151.Order67.G11.Pure
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical
local notation "V" => Fin 67

variable (G : SimpleGraph V) (X : ∀ v, SharedRoot G v 13)
    (A : Finset V) (L : Band.System) (R : Rebate)

noncomputable def paidRate (v : V) : Band.Rate :=
  entry L (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v)

noncomputable def beta (v : V) : Nat :=
  rebateAt R (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v)

theorem at_root (hd : ∀ y, G.degree y ≤ 13) (hc : Erdos151.Order67.highCount G = 23)
    (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (ok : checkPairs L R = true) (mark : Band.marks L = true) (v : V)
    (hL : strongContactFloorAt 67 13 (G.degree v) (bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x) :
    L.mu * Band.rawCorrection G X v + L.nu * Band.activeCorrection G A 13 v +
      (∑ y ∈ univ.filter (Bare G v), Band.price (paidRate G A L v) (bareDegree G y)) +
      Int.ofNat ((paidRate G A L v).q.clipped * clipSlack G v) ≤
      charge L R (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v)
        (strongContactFloorAt 67 13 (G.degree v) (bareDegree G v)) +
      Int.ofNat (beta G A R v * (4*(44-(bareDegree G v-highBareContacts G v)))) +
      (∑ y ∈ univ.filter (Bare G v), Band.rateOwed L (flag A v) (paidRate G A L v)
        (bareDegree G v) (bareDegree G y) (highBareContacts G y)) +
      ∑ y ∈ markedNbrs G v, Int.ofNat (L.prices (flag A y) (markedPrice G X y v)
        (highBareContacts G y)) := by
  have hb : bareDegree G v ≤ G.degree v := by rw [original_partition]; omega
  have ht := highBareContacts_le G v
  have h := Band.raw_gap_with_remaining G X A L hd hc.le hA v (paidRate G A L v)
    (fun g _ _ hz hu => mark_le mark (flag A v) g (hd v) hb ht hz hu) hL
  have c := Band.corrections_le_of_fee G X A L v (paidRate G A L v)
    (caps ok (flag A v) (hd v) hb ht).1 hL
  rw [Band.sum_paid]
  simp only [Band.rateOwed,charge,paidRate,beta,clipSlack,Int.ofNat_eq_natCast,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_sum,sum_add_distrib,← mul_sum] at h c ⊢
  omega

#print axioms at_root
end Erdos151.Order67.G11.Pure
