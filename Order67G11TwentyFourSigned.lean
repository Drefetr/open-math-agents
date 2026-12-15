import Order67G11TwentyFourClip
import Order67G11TwentyFourLedger
import Order67G11TwentyFourLink

/-! Apply the signed clipped prices at the same marked incidences as
the physical lower bound for the chosen link. -/
namespace Erdos151.Order67.G11.TwentyFour.Clip
open Finset SimpleGraph G12 Generalisation12.Luna Erdos151.Order67.G11.Pure
open scoped Classical

variable {n s : Nat}

theorem shifted_sum (G : SimpleGraph (Fin n)) (X : ∀ v, SharedRoot G v s)
    (P : Bool → Nat → Nat → Nat) (F : Fin n → Bool)
    (steps : ∀ f t z, t ≤ 13 → z < 26 → P f z t ≤ P f (z+1) t ∧
      (z+1 < 26 → 2 * P f (z+1) t ≤ P f z t + P f (z+2) t))
    (hd : ∀ y, G.degree y ≤ 13) :
    (∑ v, ∑ y ∈ markedNbrs G v,
      Int.ofNat (P (F y) (markedPrice G X y v) (shift (bareDegree G y) (highBareContacts G y)))) ≤
    ∑ y, Int.ofNat (mixedCost (P (F y)) (G.degree y) (bareDegree G y) (X y).I.card
      (minLink (G.degree y-bareDegree G y) (X y).I.card (X y).low) (shift (bareDegree G y) (highBareContacts G y))) := by
  have as_filter (v : Fin n) :
      (∑ y ∈ markedNbrs G v, Int.ofNat (P (F y) (markedPrice G X y v) (shift (bareDegree G y) (highBareContacts G y)))) =
        ∑ y, if v ∈ markedNbrs G y then
          Int.ofNat (P (F y) (markedPrice G X y v) (shift (bareDegree G y) (highBareContacts G y))) else 0 := by
    rw [← sum_filter]
    congr 1
    ext y
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,low_marked_flip G h⟩,
      fun h => low_marked_flip G (mem_filter.mp h).2⟩
  simp_rw [as_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  obtain ⟨increasing,convex⟩ := mixed_price_properties (P (F y)) (steps (F y))
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simpa only [Int.ofNat_eq_natCast,Nat.cast_sum] using
    Int.ofNat_le.mpr (mixed_source_bound G X (P (F y)) increasing convex hd y _
      (shift (bareDegree G y) (highBareContacts G y)) (Nat.min_le_left 13 _) (minLink_le (X y)))

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (A : Finset (Fin 67)) (L : Band.System) (R : Rebate)

theorem ledger (pairsOk : checkPairs L R = true) (marksOk : marks L = true)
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
        (minLink (G.degree v-bareDegree G v) (X v).I.card (X v).low) (shift (bareDegree G v) (highBareContacts G v))) := by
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
    Clip.at_root G X A L R hd hc hA pairsOk marksOk v (floorOK v))
  rw [sum_add_distrib] at corrections
  simp only [sum_add_distrib] at room
  have flip := paired_sum G A L R pairsOk hd
  have used := pure_sum G A L R pairsOk hd hc
  have marks := shifted_sum G X L.prices (flag A) (fun f => mixed_steps_le (steps f)) hd
  omega


#print axioms shifted_sum
#print axioms ledger
end Erdos151.Order67.G11.TwentyFour.Clip
