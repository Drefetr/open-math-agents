import Order67G11PurePoint
import Order67G11BandLedger

/-! Charge the deficit at pure high vertices from the clipped sums
of low outsiders and paths through their bare neighbours. The two
directions of every bare edge are priced together. -/
namespace Erdos151.Order67.G11.Pure
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical
local notation "V" => Fin 67

variable (G : SimpleGraph V) (X : ∀ v, SharedRoot G v 13)
    (A : Finset V) (L : Band.System) (R : Rebate)

theorem paired_sum (ok : checkPairs L R = true) (hd : ∀ y, G.degree y ≤ 13) :
    (∑ v, ∑ y ∈ univ.filter (Bare G v),
      Band.rateOwed L (flag A v) (paidRate G A L v) (bareDegree G v)
        (bareDegree G y) (highBareContacts G y)) +
    (∑ v, ∑ y ∈ univ.filter (Bare G v),
      Int.ofNat (2*beta G A R v*(G.degree y-highBareContacts G y))) ≤
    ∑ v, ∑ y ∈ univ.filter (Bare G v), Band.price (paidRate G A L v) (bareDegree G y) := by
  let u v y := owed L (flag A v) (paidRate G A L v) (beta G A R v) (bareDegree G v)
    (bareDegree G y) (highBareContacts G y) (G.degree y)
  let w v y := Band.price (paidRate G A L v) (bareDegree G y)
  have hb (v : V) : bareDegree G v ≤ G.degree v := by rw [original_partition]; omega
  have atPair (v y) : u v y + u y v ≤ w v y + w y v :=
    pair_le ok (flag A v) (flag A y) (hd v) (hb v) (highBareContacts_le G v)
      (hd y) (hb y) (highBareContacts_le G y)
  have sum := sum_le_sum (s := univ) (fun v _ =>
    sum_le_sum (s := univ.filter (Bare G v)) (fun y _ => atPair v y))
  simp only [sum_add_distrib] at sum
  rw [← sum_bare_exchange G u, ← sum_bare_exchange G w] at sum
  simp only [u,w,owed,sum_add_distrib] at sum
  omega

theorem pure_sum (ok : checkPairs L R = true) (hd : ∀ y, G.degree y ≤ 13)
    (hc : Erdos151.Order67.highCount G = 23) :
    (∑ v, Int.ofNat (beta G A R v * (4*(44-(bareDegree G v-highBareContacts G v))))) ≤
    (∑ v, Int.ofNat ((paidRate G A L v).q.clipped * clipSlack G v)) +
    ∑ v, ∑ y ∈ univ.filter (Bare G v),
      Int.ofNat (2*beta G A R v*(G.degree y-highBareContacts G y)) := by
  have hb (v : V) : bareDegree G v ≤ G.degree v := by rw [original_partition]; omega
  have bound (v) := caps ok (flag A v) (hd v) (hb v) (highBareContacts_le G v)
  have pure (x) (h : 0 < beta G A R x) : 6 ≤ bareDegree G x ∧ G.degree x = bareDegree G x := by
    unfold beta rebateAt refund at h
    split at h
    · next e => exact only_pure (flag A x) (hd x) (hb x) e
    · omega
  have cost (v x) (hv : bareDegree G v < 6) :
      beta G A R x ≤ (paidRate G A L v).q.clipped :=
    (bound x).2.1.trans ((bound v).2.2 hv)
  have h := Int.ofNat_le.mpr (pure_allowance G hc _ _ pure cost)
  simpa only [Int.ofNat_eq_natCast,Nat.cast_add,Nat.cast_sum] using h

theorem ledger (pairsOk : checkPairs L R = true) (marksOk : Band.marks L = true)
    (steps : ∀ f, mixedSteps (L.prices f) = true)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 23)
    (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (large : ∃ v ∈ A, 9 ≤ (markedNbrs G v ∩ A).card) :
    0 ≤ Band.globalCost L (Band.heavySet G).card A.card +
      (∑ v, charge L R (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v)
        (strongContactFloorAt 67 13 (G.degree v) (bareDegree G v))) +
      ∑ v, Int.ofNat (mixedCost (L.prices (flag A v)) (G.degree v) (bareDegree G v) (X v).I.card
        (fullLow (G.degree v-bareDegree G v) (X v).I.card (X v).low) (highBareContacts G v)) := by
  have hd (y : V) : G.degree y ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 y)
  have heavy := mul_nonneg (Int.natCast_nonneg L.mu)
    (heavy_bonus_nonneg G X (Band.heavySet G) h4 cap le_rfl)
  have act := mul_nonneg (Int.natCast_nonneg L.nu) (active_bonus_nonneg G A h4 cap le_rfl hA large)
  have corrections : 0 ≤ Band.globalCost L (Band.heavySet G).card A.card +
      (∑ v, (L.mu * Band.rawCorrection G X v + L.nu * Band.activeCorrection G A 13 v)) := by
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    rw [mul_add] at heavy act
    unfold Band.globalCost
    rw [add_add_add_comm]
    exact add_nonneg heavy act
  have room := sum_le_sum (s := univ) (fun v _ =>
    at_root G X A L R hd hc hA pairsOk marksOk v (strongContactFloorAt_le_lambdaSum G v h4 cap le_rfl))
  rw [sum_add_distrib] at corrections
  simp only [sum_add_distrib] at room
  have flip := paired_sum G A L R pairsOk hd
  have used := pure_sum G A L R pairsOk hd hc
  have marks := flagged_sum_le G X L.prices (flag A) (fun f => mixed_steps_le (steps f)) hd
  omega

#print axioms paired_sum
#print axioms pure_sum
#print axioms ledger
end Erdos151.Order67.G11.Pure
