import Order67G11TriplePoint
import Order67G11TriplePaired
import Order67G11TripleCover
import Order67G11TripleFunds
import Order67G11TwentyFourSigned

/-! Exchange both ends of each pair, use the actual reverse payments,
and apply the missed-contact limits only after summing. -/
namespace Erdos151.Order67.G11.Triple
open Finset SimpleGraph G12 Generalisation12.Luna Erdos151.Order67.G11.Pure
open scoped Classical
open TwentyFour (shift)
open TwentyFive (supplement surplus)
open Double (rates credit)

def net (L : Band.System) (R : Rebate) (rho : Nat) (extra boost : Boost)
    (f : Bool) (d b t : Nat) : Int :=
  let p := entry L f d b t
  adjust 26 L R rho f d b t - rawSaving L p b (extra d b t) -
    Int.ofNat (p.q.clipped * boost d b t)

theorem net_zero (L : Band.System) (R : Rebate) (rho : Nat) (f : Bool) (d b t : Nat) :
    net L R rho zeroBoost zeroBoost f d b t = adjust 26 L R rho f d b t := by
  simp [net,rawSaving,zeroBoost]

variable {rho : Nat} {m : Fin 67 → Nat} {extra boost : Boost}
    (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (A : Finset (Fin 67)) (L : Band.System) (R : Rebate)
    (pairsOk : Triple.checkPairs L R rho = true) (marksOk : TwentyFour.Clip.marks L = true)
    (steps : ∀ f, mixedSteps (L.prices f) = true)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26)
    (F : Funds G X m extra boost)
    (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (priced : L.nu = 0)

include pairsOk marksOk steps h4 cap hc F hA priced

theorem ledger_residual (bonus : Fin 67 → Nat)
    (flip : (∑ v, ∑ y ∈ univ.filter (Bare G v),
      Band.rateOwed L (flag A v) (paidRate G A L v) (bareDegree G v)
        (bareDegree G y) (highBareContacts G y)) +
    (∑ v, ∑ y ∈ univ.filter (Bare G v),
      Int.ofNat (2*rebate G R v*(G.degree y-highBareContacts G y))) + (∑ v, Int.ofNat (bonus v)) ≤
    (∑ v, ∑ y ∈ univ.filter (Bare G v), Band.price (paidRate G A L v) (bareDegree G y)) +
    ∑ v, Int.ofNat ((paidRate G A L v).q.clipped * remainder G X boost v) +
    ∑ v, Int.ofNat (lowReserve G X (paidRate G A L v) rho v)) (a : Nat) (spareOk : supplement L a = true) :
    Int.ofNat (a * ∑ v, surplus G A v) ≤ Band.globalCost L (Band.heavySet G).card A.card +
      (∑ v, (TwentyFive.charge L R (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v) (rates 26) +
        (net L R rho extra boost (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v) -
          Int.ofNat (bonus v)))) +
      ∑ v, Int.ofNat (mixedCost (L.prices (flag A v)) (G.degree v) (bareDegree G v) (X v).I.card
        (TwentyFour.minLink (G.degree v-bareDegree G v) (X v).I.card (X v).low) (shift (bareDegree G v) (highBareContacts G v))) := by
  have hd (y : Fin 67) : G.degree y ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 y)
  have corrections : 0 ≤ Band.globalCost L (Band.heavySet G).card A.card +
      (∑ v, L.mu * Band.rawCorrection G X v) := by
    have heavy := mul_nonneg (Int.natCast_nonneg L.mu)
      (heavy_bonus_nonneg G X (Band.heavySet G) h4 cap le_rfl)
    rw [← mul_sum]
    rw [mul_add] at heavy
    simpa only [Band.globalCost,priced,Nat.cast_zero,zero_mul,add_zero,Band.rawCorrection]
      using heavy
  have transfer : (∑ v, Int.ofNat (credit L * (4 * m v))) ≤
      ∑ v, Int.ofNat (credit L * (4 * Frontier.debitLimit (bareDegree G v))) := by
    simp only [Int.ofNat_eq_natCast,← Nat.cast_sum,← mul_sum]
    exact Int.ofNat_le.mpr (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ F.base.total))
  have ha (v : Fin 67) : flag A v = true → a ≤ (paidRate G A L v).extra := by
    have hb : bareDegree G v ≤ G.degree v := by rw [original_partition]; omega
    exact of_decide_eq_true (indexed_sound spareOk (flag A v) (hd v) hb (highBareContacts_le G v))
  have room := sum_le_sum (s := univ) (fun v _ =>
    at_root G X A L R F hd hc hA pairsOk marksOk priced a ha v (covers_low G X h4 cap hc v))
  simp only [sum_add_distrib,sum_sub_distrib] at room
  have used := Triple.low_sum G A L R pairsOk hd hc
  have marks := TwentyFour.Clip.shifted_sum G X L.prices (flag A) (fun f => mixed_steps_le (steps f)) hd
  rw [mul_sum, show Int.ofNat (∑ v, a * surplus G A v) = ∑ v, Int.ofNat (a * surplus G A v) by
    simp only [Int.ofNat_eq_natCast,Nat.cast_sum]]
  have reversePay := exchange_cost G rho
  simp only [net,adjust,sum_add_distrib,sum_sub_distrib]
  unfold paidRate at room flip used
  unfold rebate at used flip
  unfold beta at room
  omega

theorem ledger_bonus (bonus : Fin 67 → Nat)
    (flip : (∑ v, ∑ y ∈ univ.filter (Bare G v),
      Band.rateOwed L (flag A v) (paidRate G A L v) (bareDegree G v)
        (bareDegree G y) (highBareContacts G y)) +
    (∑ v, ∑ y ∈ univ.filter (Bare G v),
      Int.ofNat (2*rebate G R v*(G.degree y-highBareContacts G y))) + (∑ v, Int.ofNat (bonus v)) ≤
    (∑ v, ∑ y ∈ univ.filter (Bare G v), Band.price (paidRate G A L v) (bareDegree G y)) +
    ∑ v, Int.ofNat ((paidRate G A L v).q.clipped * remainder G X boost v)) (a : Nat) (spareOk : supplement L a = true) :
    Int.ofNat (a * ∑ v, surplus G A v) ≤ Band.globalCost L (Band.heavySet G).card A.card +
      (∑ v, (TwentyFive.charge L R (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v) (rates 26) +
        (net L R rho extra boost (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v) -
          Int.ofNat (bonus v)))) +
      ∑ v, Int.ofNat (mixedCost (L.prices (flag A v)) (G.degree v) (bareDegree G v) (X v).I.card
        (TwentyFour.minLink (G.degree v-bareDegree G v) (X v).I.card (X v).low) (shift (bareDegree G v) (highBareContacts G v))) := by
  apply ledger_residual G X A L R pairsOk marksOk steps h4 cap hc F hA priced bonus _ a spareOk
  exact le_trans flip (le_add_of_nonneg_right (sum_nonneg fun _ _ => Int.natCast_nonneg _))

theorem ledger_extra (a : Nat) (spareOk : supplement L a = true) :
    Int.ofNat (a * ∑ v, surplus G A v) ≤ Band.globalCost L (Band.heavySet G).card A.card +
      (∑ v, (TwentyFive.charge L R (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v) (rates 26) +
        net L R rho extra boost (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v))) +
      ∑ v, Int.ofNat (mixedCost (L.prices (flag A v)) (G.degree v) (bareDegree G v) (X v).I.card
        (TwentyFour.minLink (G.degree v-bareDegree G v) (X v).I.card (X v).low) (shift (bareDegree G v) (highBareContacts G v))) := by
  have hd (y : Fin 67) : G.degree y ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 y)
  have bonus := ledger_bonus G X A L R pairsOk marksOk steps h4 cap hc F hA priced (fun _ => 0)
  simp only [Int.ofNat_eq_natCast,Nat.cast_zero,sum_const_zero,add_zero,sub_zero] at bonus
  apply bonus _ a spareOk
  exact le_trans (Triple.paired_sum G A L R pairsOk hd)
    (le_add_of_nonneg_right (sum_nonneg fun v _ => Int.natCast_nonneg _))

theorem ledger :
    0 ≤ Band.globalCost L (Band.heavySet G).card A.card +
      (∑ v, (TwentyFive.charge L R (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v) (rates 26) +
        net L R rho extra boost (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v))) +
      ∑ v, Int.ofNat (mixedCost (L.prices (flag A v)) (G.degree v) (bareDegree G v) (X v).I.card
        (TwentyFour.minLink (G.degree v-bareDegree G v) (X v).I.card (X v).low) (shift (bareDegree G v) (highBareContacts G v))) := by
  have empty : supplement L 0 = true := by
    simp [supplement,indexed]
  simpa only [zero_mul,Int.ofNat_eq_natCast,Nat.cast_zero] using
    ledger_extra G X A L R pairsOk marksOk steps h4 cap hc F hA priced 0 empty

#print axioms ledger_residual
#print axioms ledger_bonus
#print axioms ledger_extra
#print axioms ledger
end Erdos151.Order67.G11.Triple
