import Order67G11TwentyFiveGap

/-! Combine bare and marked prices at one root. The amount available
for a rebate is zero at high roots. -/
namespace Erdos151.Order67.G11.TwentyFive.Clip
open Finset SimpleGraph G12 Generalisation12.Luna Erdos151.Order67.G11.Pure
open scoped Classical
open Band
open TwentyFour (shift)

variable {K : Budget} (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (A : Finset (Fin 67)) (L : Band.System)

variable (R : Rebate)
theorem at_root (hd : ∀ y, G.degree y ≤ 13) (hc : Erdos151.Order67.highCount G = K.highs)
    (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (ok : checkPairs L R = true) (mark : TwentyFour.Clip.marks L = true) (priced : K.priceGuard L = 0)
    (a : Nat) (extra : ∀ v, flag A v = true → a ≤ (paidRate G A L v).extra) (v : Fin 67)
    (hL : K.raw (G.degree v) (bareDegree G v) (highBareContacts G v) ≤
      (∑ x ∈ coverOutsiders G v, contactLambda2 G v x) ∧
      K.clip (G.degree v) (bareDegree G v) (highBareContacts G v) ≤
      (∑ x ∈ coverOutsiders G v, contactLambda2 G v x) + clipSlack G v) :
    L.mu * TwentyFour.rawCorrection G X v + Int.ofNat (a * surplus G A v) +
      (∑ y ∈ univ.filter (Bare G v), Band.price (paidRate G A L v) (bareDegree G y)) +
      Int.ofNat ((paidRate G A L v).q.clipped * lowSlack G v) ≤
      charge L R (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v) K +
      Int.ofNat (beta G A R v * (4*(67-K.highs-(bareDegree G v-highBareContacts G v)))) +
      (∑ y ∈ univ.filter (Bare G v), Band.rateOwed L (flag A v) (paidRate G A L v)
        (bareDegree G v) (bareDegree G y) (highBareContacts G y)) +
      ∑ y ∈ markedNbrs G v, Int.ofNat (L.prices (flag A y) (markedPrice G X y v)
        (shift (bareDegree G y) (highBareContacts G y))) := by
  have noNu := K.noNu priced
  have hb : bareDegree G v ≤ G.degree v := by rw [original_partition]; omega
  have ht := highBareContacts_le G v
  have h := gap (K:=K) G X A L hd hc.le hA v (paidRate G A L v) a (extra v)
    (fun g _ _ hz hu => TwentyFour.Clip.mark_le mark (flag A v) g (hd v) hb ht hz hu)
    (spend (K:=K) G v hL)
  have c := correction (K:=K) G X L priced v (paidRate G A L v)
    (caps ok (flag A v) (hd v) hb ht).1 hL.1
  rw [Band.sum_paid]
  simp only [Band.rateOwed,charge,paidRate,beta,noNu,Nat.cast_zero,ite_self,zero_mul,add_zero,Int.ofNat_eq_natCast,Nat.cast_mul,
    Nat.cast_ofNat] at h c ⊢
  omega

#print axioms at_root
end Erdos151.Order67.G11.TwentyFive.Clip
