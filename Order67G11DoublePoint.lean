import Order67G11DoubleCorrection

/-! Compare the physical payment at one root with its numerical charge.
The missed contacts are counted at their source in this inequality.
The sum will move them to their heavy endpoints. -/
namespace Erdos151.Order67.G11.Double
open Finset SimpleGraph G12 Generalisation12.Luna
open Erdos151.Order67.G11.Pure Band
open TwentyFour (shift)
open scoped Classical

variable {K : Nat} {m : Fin 67 → Nat} (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (A : Finset (Fin 67)) (L : Band.System) (R : Rebate) (C : Conditions G X K m)
include C

theorem at_root (hd : ∀ y, G.degree y ≤ 13) (hc : Erdos151.Order67.highCount G = K)
    (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (ok : checkPairs L R = true) (mark : TwentyFour.Clip.marks L = true) (priced : L.nu = 0)
    (a : Nat) (extra : ∀ v, flag A v = true → a ≤ (paidRate G A L v).extra) (v : Fin 67) :
    L.mu * Band.rawCorrection G X v + Int.ofNat (a * TwentyFive.surplus G A v) +
      (∑ y ∈ univ.filter (Bare G v), Band.price (paidRate G A L v) (bareDegree G y)) +
      Int.ofNat ((paidRate G A L v).q.clipped * TwentyFive.lowSlack G v) ≤
      TwentyFive.charge L R (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v) (rates K) +
      (Int.ofNat (credit L * (4 * m v)) - saving L (paidRate G A L v) (G.degree v) (bareDegree G v)) +
      Int.ofNat (beta G A R v * (4*(67-K-(bareDegree G v-highBareContacts G v)))) +
      (∑ y ∈ univ.filter (Bare G v), Band.rateOwed L (flag A v) (paidRate G A L v)
        (bareDegree G v) (bareDegree G y) (highBareContacts G y)) +
      ∑ y ∈ markedNbrs G v, Int.ofNat (L.prices (flag A y) (markedPrice G X y v)
        (shift (bareDegree G y) (highBareContacts G y))) := by
  have hb : bareDegree G v ≤ G.degree v := by rw [original_partition]; omega
  have ht := highBareContacts_le G v
  have h := TwentyFive.Clip.gap (K:=rates K) G X A L hd hc.le hA v (paidRate G A L v) a (extra v)
    (fun g _ _ hz hu => TwentyFour.Clip.mark_le mark (flag A v) g (hd v) hb ht hz hu) (C.clip v)
  have c := correction G X A L C hA v (caps ok (flag A v) (hd v) hb ht).1
  rw [Band.sum_paid]
  simp only [Band.rateOwed,TwentyFive.charge,paidRate,beta,priced,Nat.cast_zero,
    ite_self,zero_mul,add_zero,Int.ofNat_eq_natCast,Nat.cast_mul,Nat.cast_ofNat,
    show (rates K).highs = K from rfl] at h c ⊢
  omega

#print axioms at_root
end Erdos151.Order67.G11.Double
