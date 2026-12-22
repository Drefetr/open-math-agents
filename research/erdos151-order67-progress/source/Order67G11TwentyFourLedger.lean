import Order67G11TwentyFourLedgerPoint

/-! Sum the charges over the same chosen links and the same flagged
set. A zero active coefficient permits an empty flagged set. -/
namespace Erdos151.Order67.G11.TwentyFour
open Finset SimpleGraph G12 Generalisation12.Luna Erdos151.Order67.G11.Pure
open scoped Classical

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (A : Finset (Fin 67)) (L : Band.System) (R : Rebate)

theorem ledger (pairsOk : checkPairs L R = true) (marksOk : Band.marks L = true)
    (steps : ∀ f, mixedSteps (L.prices f) = true)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 24)
    (floorOK : ∀ v, floor (G.degree v) (bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x)
    (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (large : L.nu = 0 ∨ ∃ v ∈ A, 9 ≤ (markedNbrs G v ∩ A).card) :
    0 ≤ Band.globalCost L (Band.heavySet G).card A.card +
      (∑ v, charge L R (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v)
        (floor (G.degree v) (bareDegree G v))) +
      ∑ v, Int.ofNat (mixedCost (L.prices (flag A v)) (G.degree v) (bareDegree G v) (X v).I.card
        (fullLow (G.degree v-bareDegree G v) (X v).I.card (X v).low) (highBareContacts G v)) := by
  have hd (y : (Fin 67)) : G.degree y ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 y)
  have heavy := mul_nonneg (Int.natCast_nonneg L.mu)
    (heavy_bonus_nonneg G (Band.heavySet G) X h4 cap floorOK)
  have act : 0 ≤ (L.nu : Int) * (4 * (A.card : Int) * ((A.card : Int) - 9) - 50 +
      ∑ v, activeCorrection G A v) := by
    rcases large with zero | exists_large
    · simp [zero]
    simp_rw [active_eq G A hA]
    exact mul_nonneg (Int.natCast_nonneg L.nu) (active_bonus_nonneg G A h4 cap le_rfl hA exists_large)
  have corrections : 0 ≤ Band.globalCost L (Band.heavySet G).card A.card +
      (∑ v, (L.mu * rawCorrection G X v + L.nu * activeCorrection G A v)) := by
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    rw [mul_add] at heavy act
    unfold Band.globalCost
    rw [add_add_add_comm]
    exact add_nonneg heavy act
  have room := sum_le_sum (s := univ) (fun v _ =>
    at_root G X A L R hd hc hA pairsOk marksOk v (floorOK v))
  rw [sum_add_distrib] at corrections
  simp only [sum_add_distrib] at room
  have flip := paired_sum G A L R pairsOk hd
  have used := pure_sum G A L R pairsOk hd hc
  have marks := flagged_sum_le G X L.prices (flag A) (fun f => mixed_steps_le (steps f)) hd
  omega


#print axioms ledger
end Erdos151.Order67.G11.TwentyFour
