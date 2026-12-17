import Order67G11ExtendedPhysical
import Order67G11ElevenColourCost
import Order67G11TenPaired
import Order67G11TwentyFiveColourPhysical

/-! In the colourable case use the same contact estimate with the empty
active set. The comparison supplies the required edge bound. -/
namespace Erdos151.Order67.G11.Eleven.Colour
open Extended Frontier.Transfer Finset SimpleGraph G12 Generalisation12.Luna G11Core RootedColoring
open Erdos151.Order67.G11.Pure
open Erdos151.Order67.G11.Triple
open Erdos151.Order67.G11.Eleven
open Double (rates actual_eligible)
open scoped Classical
set_option maxHeartbeats 760000

theorem exclude {rho zRate zFloor : Nat} {P : Schedule} {early : Bool} {m : Fin 67 → Nat} (G : SimpleGraph (Fin 67))
    (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) (F : Triple.Funds G X m rawPlus (Eight.clip P.cut126 P.cut128))
    {T : TwentyFive.Colour.Offer} (ok : Passed 26 T rho zRate P early) (free : T.square = 0)
    (width : T.width = factor early * unit T early)
    (bound : 3*(lower early + ∑ v, psi (G.degree v) (bareDegree G v)) ≤ factor early * Flow.afterLeaves X)
    (short : Ready G P) (z : zFloor ≤ zTotal G)
    (neg : population 26 T zRate zFloor early (Band.heavySet G).card < 0)
    (good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) : False := by
  let g := fun v => score 26 T rho zRate P early (G.degree v) (bareDegree G v) (X v).I.card
    (highBareContacts G v) (X v).low
  have zs := paid G (U:=terms P zRate) (zFloor:=zFloor) (fun _ => z)
  let act := fun v => active T.base.L rho false (G.degree v) (bareDegree G v) (highBareContacts G v)
  let actTerm := fun v => if G.degree v = 13 ∧ bareDegree G v < 6 then
      Int.ofNat (Triple.difference (Pure.entry T.base.L false (G.degree v) (bareDegree G v)
        (highBareContacts G v)) rho)
    else 0
  let bonus := fun v => P.bonus T.base.L (flag ∅ v) (G.degree v) (bareDegree G v)
    (highBareContacts G v) + act v
  have term (v) : Int.ofNat (bonus v) =
      Int.ofNat (P.bonus T.base.L (flag ∅ v) (G.degree v) (bareDegree G v)
        (highBareContacts G v)) + actTerm v := by
    dsimp only [bonus, act, actTerm]
    simp only [Int.ofNat_eq_natCast, Nat.cast_add]
    congr 1
    unfold active
    split_ifs <;> simp
  have hsum : (∑ v, Int.ofNat (bonus v)) =
      (∑ v, Int.ofNat (P.bonus T.base.L (flag ∅ v) (G.degree v) (bareDegree G v)
        (highBareContacts G v))) + ∑ v, actTerm v := by
    simp only [term, sum_add_distrib]
  have flip0 := paired_sum G X ∅ T.base.L T.rebate h4 cap hc ok.pairsOk short
    (fun _ v hv => by simp [flag] at hv)
  have lowact : (∑ v, actTerm v) ≤
      ∑ v, Int.ofNat (Triple.lowReserve G X (Pure.paidRate G ∅ T.base.L v) rho v) := by
    apply sum_le_sum
    intro v _
    by_cases hv : G.degree v = 13 ∧ bareDegree G v < 6
    · dsimp only [actTerm]
      rw [if_pos hv]
      apply Int.ofNat_le.mpr
      have h := rate_paid G X h4 cap hc (base ok.pairsOk) ∅ v hv.1 (by omega)
      simpa [Pure.paidRate, flag] using h
    · dsimp only [actTerm]
      rw [if_neg hv]
      exact Int.natCast_nonneg _
  have flip : (∑ v, ∑ y ∈ univ.filter (Bare G v),
      Band.rateOwed T.base.L (flag ∅ v) (paidRate G ∅ T.base.L v) (bareDegree G v)
        (bareDegree G y) (highBareContacts G y)) +
    (∑ v, ∑ y ∈ univ.filter (Bare G v),
      Int.ofNat (2*rebate G T.rebate v*(G.degree y-highBareContacts G y))) +
    (∑ v, Int.ofNat (bonus v)) ≤
    (∑ v, ∑ y ∈ univ.filter (Bare G v), Band.price (paidRate G ∅ T.base.L v) (bareDegree G y)) +
    ∑ v, Int.ofNat ((paidRate G ∅ T.base.L v).q.clipped *
      Triple.remainder G X (Eight.clip P.cut126 P.cut128) v) +
    ∑ v, Int.ofNat (Triple.lowReserve G X (paidRate G ∅ T.base.L v) rho v) := by
    rw [hsum]
    have hadd := Int.add_le_add flip0 lowact
    simpa only [add_assoc] using hadd
  have spare : TwentyFive.supplement T.base.L 0 = true := by
    simp [TwentyFive.supplement,Pure.indexed]
  have paid := Triple.ledger_residual G X ∅ T.base.L T.rebate (Eleven.base ok.pairsOk)
    ok.marksOk ok.steps h4 cap hc F (by simp) ok.priced bonus flip 0 spare
  have empty : ∀ v : Fin 67, flag ∅ v = false := by simp [flag]
  simp only [zero_mul,show Int.ofNat 0 = 0 by rfl,card_empty,empty,sum_add_distrib,sum_sub_distrib] at paid
  rw [hsum] at paid
  dsimp only [actTerm] at paid
  simp only [empty] at paid
  have sel := TwentyFive.Colour.selected_sum G X T good
  have wide := width_bound G X T early width bound
  simp only [sum_sub_distrib,← mul_sum,sum_add_distrib] at wide
  have lo : (unit T early : Int) * 3 * lower early + Int.ofNat (zRate * zFloor) ≤
      Band.globalCost T.base.L (Band.heavySet G).card 0 + ∑ v, g v := by
    simp only [g,score,Extended.Colour.score,TwentyFive.Colour.score,free,Nat.cast_zero,zero_mul,sub_zero,
      adjust_eq,show Int.ofNat 0 = 0 by rfl,sum_add_distrib,sum_sub_distrib,
      ← mul_sum]
    simp only [terms] at zs ⊢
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
end Erdos151.Order67.G11.Eleven.Colour
