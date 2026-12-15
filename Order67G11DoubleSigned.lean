import Order67G11DoublePoint
import Order67G11TwentyFourSigned

/-! Each missed contact appears once at each endpoint. Replace the
total number of missed pairs by the sum of the endpoint bounds,
then use the two directions of the same bare and marked edges. -/
namespace Erdos151.Order67.G11.Double
open Finset SimpleGraph G12 Generalisation12.Luna Erdos151.Order67.G11.Pure
open scoped Classical
open TwentyFour (shift)
open TwentyFive (supplement surplus low_sum)

variable {K : Nat} {m : Fin 67 → Nat} (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (A : Finset (Fin 67)) (L : Band.System) (R : Rebate)
    (pairsOk : checkPairs L R = true) (marksOk : TwentyFour.Clip.marks L = true)
    (steps : ∀ f, mixedSteps (L.prices f) = true)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = K)
    (C : Conditions G X K m)
    (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (priced : L.nu = 0)

include pairsOk marksOk steps h4 cap hc C hA priced

theorem ledger_extra (a : Nat) (spareOk : supplement L a = true) :
    Int.ofNat (a * ∑ v, surplus G A v) ≤ Band.globalCost L (Band.heavySet G).card A.card +
      (∑ v, (TwentyFive.charge L R (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v) (rates K) +
        adjust L (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v))) +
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
    exact Int.ofNat_le.mpr (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ C.total))
  have extra (v : Fin 67) : flag A v = true → a ≤ (paidRate G A L v).extra := by
    have hb : bareDegree G v ≤ G.degree v := by rw [original_partition]; omega
    exact of_decide_eq_true (indexed_sound spareOk (flag A v) (hd v) hb (highBareContacts_le G v))
  have room := sum_le_sum (s := univ) (fun v _ =>
    at_root G X A L R C hd hc hA pairsOk marksOk priced a extra v)
  simp only [sum_add_distrib,sum_sub_distrib] at room
  have flip := paired_sum G A L R pairsOk hd
  have used := low_sum G A L R pairsOk hd hc
  have marks := TwentyFour.Clip.shifted_sum G X L.prices (flag A) (fun f => mixed_steps_le (steps f)) hd
  rw [mul_sum, show Int.ofNat (∑ v, a * surplus G A v) = ∑ v, Int.ofNat (a * surplus G A v) by
    simp only [Int.ofNat_eq_natCast,Nat.cast_sum]]
  simp only [adjust,sum_add_distrib,sum_sub_distrib]
  unfold paidRate at room flip used
  omega

theorem ledger :
    0 ≤ Band.globalCost L (Band.heavySet G).card A.card +
      (∑ v, (TwentyFive.charge L R (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v) (rates K) +
        adjust L (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v))) +
      ∑ v, Int.ofNat (mixedCost (L.prices (flag A v)) (G.degree v) (bareDegree G v) (X v).I.card
        (TwentyFour.minLink (G.degree v-bareDegree G v) (X v).I.card (X v).low) (shift (bareDegree G v) (highBareContacts G v))) := by
  have empty : supplement L 0 = true := by
    simp [supplement,indexed]
  simpa only [zero_mul,Int.ofNat_eq_natCast,Nat.cast_zero] using
    ledger_extra (K:=K) G X A L R pairsOk marksOk steps h4 cap hc C hA priced 0 empty

#print axioms ledger_extra
#print axioms ledger
end Erdos151.Order67.G11.Double
