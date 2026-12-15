import Order67G11DoubleScan
import Order67G11DoubleSigned
import Order67G11TwentyFivePhysical

/-! The numerical checks run over every profile that can arise from
the graph and the chosen retained sets. The contact adjustment changes
the sum of local scores and leaves the population bound unchanged. -/
namespace Erdos151.Order67.G11.Double
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open scoped Classical

variable {K : Nat} {m : Fin 67 → Nat} (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = K) (C : Conditions G X K m)

include h4 cap

theorem actual_eligible (v : Fin 67) :
    eligible (G.degree v) (bareDegree G v) (X v).I.card (highBareContacts G v) := by
  have hd (y : Fin 67) : G.degree y ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 y)
  exact ⟨⟨(retained_anchor_limits h4 cap (X v)).1, anchor_twelve_limit h4 cap (X v)⟩,
    (strongContactFloorAt_le_lambdaSum G v h4 cap le_rfl).trans (lambda_upper G hd v)⟩

include hc C

theorem exclude {r : TwentyFive.Requirement} {T : TwentyFive.Offer}
    (ne : (live G univ).Nonempty) (ok : Valid K T r) (req : TwentyFive.Satisfied G X r)
    (neg : population K T r (Band.heavySet G).card < 0) : False := by
  let A := live G univ
  let a := fun v => adjust T.base.L (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v)
  let g := fun v => TwentyFive.physical G X T r A v (rates K) + a v
  have cost := ledger_extra G X A T.base.L T.rebate ok.pairsOk ok.marksOk ok.steps
    h4 cap hc C (TwentyFive.live_marked G) ok.priced T.outside ok.spareOk
  have lo := TwentyFive.lower_of_ledger (K:=rates K) (T:=T) G X a ne req
    ok.useTri ok.useOdd ok.useMiss cost
  have point (v) : g v ≤ Band.localBound T.base (flag A v) (bareDegree G v) := by
    have hd : G.degree v ≤ 13 := by
      simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
    have part := original_partition G v
    exact ok.score_le hd (by omega : bareDegree G v ≤ G.degree v)
      (retention_le G X v) (highBareContacts_le G v) (count_le G X v)
      (actual_eligible G X h4 cap v) (X v).lookup _ (TwentyFive.live_cut G X h4 cap v)
  have core := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (live_minimum_eight ne).1) ok.paidCore
  have hi := TwentyFive.sum_local G T.base A 21 g hc ok.priced core point
  unfold population TwentyFive.population at neg
  simp only [show (rates K).highs = K from rfl] at neg
  dsimp only [A,g,a] at lo hi
  omega

#print axioms actual_eligible
#print axioms exclude
end Erdos151.Order67.G11.Double
