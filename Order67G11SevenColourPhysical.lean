import Order67G11ExtendedPhysical
import Order67G11SevenColourCost
import Order67G11TwentyFiveColourPhysical

/-! In the colourable case use the same contact estimate with the empty
active set. The comparison supplies the required edge bound. -/
namespace Erdos151.Order67.G11.Seven.Colour
open Extended Frontier.Transfer Finset SimpleGraph G12 Generalisation12.Luna G11Core RootedColoring
open Double (rates actual_eligible)
open scoped Classical
set_option maxHeartbeats 500000

theorem exclude {rho zFloor : Nat} {U : Terms} {m : Fin 67 → Nat} (G : SimpleGraph (Fin 67))
    (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) (F : Triple.Funds G X m U.raw U.clip)
    {T : TwentyFive.Colour.Offer} (ok : Passed 26 T rho U) (free : T.square = 0)
    (width : T.width = 10 * unit T)
    (bound : (∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) →
      3*(12895 + ∑ v, psi (G.degree v) (bareDegree G v)) ≤ 10*Flow.afterLeaves X)
    (z : U.zRate ≠ 0 → zFloor ≤ zTotal G)
    (neg : population 26 T U.zRate zFloor (Band.heavySet G).card < 0) :
    ¬ ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c := by
  intro good
  let g := fun v => score 26 T rho U (G.degree v) (bareDegree G v) (X v).I.card
    (highBareContacts G v) (X v).low
  have zs := paid G (U:=U) z
  have paid := Triple.ledger G X ∅ T.base.L T.rebate ok.pairsOk ok.marksOk ok.steps
    h4 cap hc F (by simp) ok.priced
  have empty : ∀ v : Fin 67, flag ∅ v = false := by simp [flag]
  simp only [card_empty,empty,sum_add_distrib] at paid
  have sel := TwentyFive.Colour.selected_sum G X T good
  have wide := width_bound G X T width (bound good)
  simp only [sum_sub_distrib,← mul_sum,sum_add_distrib] at wide
  have lo : (unit T : Int)*38685 + Int.ofNat (U.zRate * zFloor) ≤
      Band.globalCost T.base.L (Band.heavySet G).card 0 + ∑ v, g v := by
    simp only [g,score,Extended.Colour.score,TwentyFive.Colour.score,free,Nat.cast_zero,zero_mul,sub_zero,
      adjust_eq,show Int.ofNat 0 = 0 by rfl,sum_add_distrib,sum_sub_distrib,
      ← mul_sum]
    omega
  have point (v) : g v ≤ Band.localBound T.base (flag ∅ v) (bareDegree G v) := by
    have hd : G.degree v ≤ 13 := by
      simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
    have part := original_partition G v
    rw [empty]
    exact ok.score_le hd (by omega : bareDegree G v ≤ G.degree v)
      (retention_le G X v) (highBareContacts_le G v)
      (actual_eligible G X h4 cap v) (X v).lookup
  have hi := TwentyFive.sum_local G T.base ∅ 0 g hc ok.priced (by simp) point
  simp only [card_empty] at hi
  simp only [population,
    show (rates 26).highs = 26 from rfl] at neg
  omega

#print axioms exclude
end Erdos151.Order67.G11.Seven.Colour
