import Order67G11TwentyFivePoint
import Order67G11TwentyFourSigned

/-! The same retained links determine the prices in both directions of
each marked edge. The surplus term is available even when the active
set is empty, in which case it is zero. -/
namespace Erdos151.Order67.G11.TwentyFive.Clip
open Finset SimpleGraph G12 Generalisation12.Luna Erdos151.Order67.G11.Pure
open scoped Classical
open TwentyFour (shift)

variable {K : Budget} (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (A : Finset (Fin 67)) (L : Band.System) (R : Rebate)
    (pairsOk : checkPairs L R = true) (marksOk : TwentyFour.Clip.marks L = true)
    (steps : ∀ f, mixedSteps (L.prices f) = true)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = K.highs)
    (floorOK : ∀ v, K.raw (G.degree v) (bareDegree G v) (highBareContacts G v) ≤
      (∑ x ∈ coverOutsiders G v, contactLambda2 G v x) ∧
      K.clip (G.degree v) (bareDegree G v) (highBareContacts G v) ≤
      (∑ x ∈ coverOutsiders G v, contactLambda2 G v x) + clipSlack G v)
    (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (priced : K.priceGuard L = 0)

include pairsOk marksOk steps h4 cap hc floorOK hA priced

theorem ledger_extra (a : Nat) (spareOk : supplement L a = true) :
    Int.ofNat (a * ∑ v, surplus G A v) ≤ Band.globalCost L (Band.heavySet G).card A.card +
      (∑ v, charge L R (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v) K) +
      ∑ v, Int.ofNat (mixedCost (L.prices (flag A v)) (G.degree v) (bareDegree G v) (X v).I.card
        (TwentyFour.minLink (G.degree v-bareDegree G v) (X v).I.card (X v).low) (shift (bareDegree G v) (highBareContacts G v))) := by
  have hd (y : Fin 67) : G.degree y ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 y)
  have noNu := K.noNu priced
  have corrections : 0 ≤ Band.globalCost L (Band.heavySet G).card A.card +
      (∑ v, L.mu * TwentyFour.rawCorrection G X v) := by
    by_cases zero : L.mu = 0
    · simp [Band.globalCost,zero,noNu]
    have full := K.full_of_price priced zero
    have heavy := mul_nonneg (Int.natCast_nonneg L.mu)
      (TwentyFour.heavy_bonus_nonneg G (Band.heavySet G) X h4 cap
        (fun v => floor_le.trans (by
          simpa only [Budget.raw,full,if_true] using (floorOK v).1)))
    rw [← mul_sum]
    rw [mul_add] at heavy
    simpa only [Band.globalCost,noNu,Nat.cast_zero,zero_mul,add_zero,TwentyFour.rawCorrection]
      using heavy
  have extra (v : Fin 67) : flag A v = true → a ≤ (paidRate G A L v).extra := by
    have hb : bareDegree G v ≤ G.degree v := by rw [original_partition]; omega
    exact of_decide_eq_true (indexed_sound spareOk (flag A v) (hd v) hb (highBareContacts_le G v))
  have room := sum_le_sum (s := univ) (fun v _ =>
    at_root (K:=K) G X A L R hd hc hA pairsOk marksOk priced a extra v (floorOK v))
  simp only [sum_add_distrib] at room
  have flip := paired_sum G A L R pairsOk hd
  have used := low_sum G A L R pairsOk hd hc
  have marks := TwentyFour.Clip.shifted_sum G X L.prices (flag A) (fun f => mixed_steps_le (steps f)) hd
  rw [mul_sum, show Int.ofNat (∑ v, a * surplus G A v) = ∑ v, Int.ofNat (a * surplus G A v) by
    simp only [Int.ofNat_eq_natCast,Nat.cast_sum]]
  omega

theorem ledger :
    0 ≤ Band.globalCost L (Band.heavySet G).card A.card +
      (∑ v, charge L R (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v) K) +
      ∑ v, Int.ofNat (mixedCost (L.prices (flag A v)) (G.degree v) (bareDegree G v) (X v).I.card
        (TwentyFour.minLink (G.degree v-bareDegree G v) (X v).I.card (X v).low) (shift (bareDegree G v) (highBareContacts G v))) := by
  have empty : supplement L 0 = true := by
    simp [supplement,indexed]
  simpa only [zero_mul,Int.ofNat_eq_natCast,Nat.cast_zero] using
    ledger_extra (K:=K) G X A L R pairsOk marksOk steps h4 cap hc floorOK hA priced 0 empty

#print axioms ledger_extra
#print axioms ledger
end Erdos151.Order67.G11.TwentyFive.Clip
