import Order67G11TripleCorrection
import Order67G11TripleGap

/-! The root uses its own contact budget. The inequality keeps both
endpoints of reverse payments and counts missed pairs at their source. -/
namespace Erdos151.Order67.G11.Triple
open Finset SimpleGraph G12 Generalisation12.Luna
open Erdos151.Order67.G11.Pure Band
open TwentyFour (shift)
open Double (rates credit)
open scoped Classical

variable {m : Fin 67 → Nat} {rho : Nat} {extra boost : Boost}
    (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (A : Finset (Fin 67)) (L : Band.System) (R : Rebate) (F : Funds G X m extra boost)
include F

theorem at_root (hd : ∀ y, G.degree y ≤ 13) (hc : Erdos151.Order67.highCount G = 26)
    (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (ok : Triple.checkPairs L R rho = true) (mark : TwentyFour.Clip.marks L = true) (priced : L.nu = 0)
    (a : Nat) (ha : ∀ v, flag A v = true → a ≤ (paidRate G A L v).extra) (v : Fin 67)
    (repair : CoversLow G X v) :
    let d := G.degree v
    let b := bareDegree G v
    let t := highBareContacts G v
    let p := paidRate G A L v
    L.mu * Band.rawCorrection G X v + Int.ofNat (a * TwentyFive.surplus G A v) +
      (∑ y ∈ univ.filter (Bare G v), Band.price p (bareDegree G y)) +
      Int.ofNat (p.q.clipped * lowSlack G v) + Int.ofNat (rho * incoming G v) +
      Int.ofNat (p.q.clipped * remainder G X boost v) +
      Int.ofNat (lowReserve G X p rho v) ≤
      TwentyFive.charge L R (flag A v) d b t (rates 26) +
      Int.ofNat (credit L * (4 * m v)) + Int.ofNat (rho * outgoing G v) - saving L p d b -
      Int.ofNat (gain p rho d b) - rawSaving L p b (extra d b t) - Int.ofNat (p.q.clipped * boost d b t) +
      Int.ofNat (beta G A R v * (4*(67-26-(b-t)))) +
      (∑ y ∈ univ.filter (Bare G v), Band.rateOwed L (flag A v) p
        b (bareDegree G y) (highBareContacts G y)) +
      ∑ y ∈ markedNbrs G v, Int.ofNat (L.prices (flag A y) (markedPrice G X y v)
        (shift (bareDegree G y) (highBareContacts G y))) := by
  intro d b t p
  have hb : bareDegree G v ≤ G.degree v := by rw [original_partition]; omega
  have ht := highBareContacts_le G v
  have h := gap G X A L hd hA v p a (ha v)
    (fun g _ _ hz hu => TwentyFour.Clip.mark_le mark (flag A v) g (hd v) hb ht hz hu)
  have bounds := Triple.caps ok (flag A v) (hd v) hb ht
  have c := correction G X A L F hA hc v (hd v) bounds.1 bounds.2.2.2 repair
  rw [Band.sum_paid]
  simp only [Band.rateOwed,TwentyFive.charge,p,d,b,t,paidRate,beta,priced,Nat.cast_zero,
    ite_self,zero_mul,add_zero,Int.ofNat_eq_natCast,Nat.cast_mul,Nat.cast_ofNat,
    equal_rates,Nat.sub_self,mul_zero,sub_zero,show (rates 26).highs = 26 from rfl] at h c ⊢
  omega

#print axioms at_root
end Erdos151.Order67.G11.Triple
