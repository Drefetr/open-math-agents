import Order67G11ExtendedAccounting

/-! Apply the local bounds and the corrected deletion target to
the same graph, retained links and active set. -/
namespace Erdos151.Order67.G11.Extended
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open Double (rates actual_eligible)
open scoped Classical

variable {rho zFloor : Nat} {U : Terms} {m : Fin 67 → Nat} (G : SimpleGraph (Fin 67))
    (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) (F : Triple.Funds G X m U.raw U.clip)

theorem same_score (T : TwentyFive.Offer) (r : TwentyFive.Requirement)
    (amt : Nat) (A : Finset (Fin 67)) (v : Fin 67) :
    TwentyFive.physical G X T ({r with target := r.target + amt}) A v (rates 26) =
      TwentyFive.physical G X T r A v (rates 26) := by
  simp only [TwentyFive.physical,TwentyFive.score,TwentyFive.Requirement.row,
    TwentyThree.Requirement.localCost,TwentyThree.Requirement.evaluate]

private theorem finish {B p q c z t f o i j : Int}
    (lo : 0 ≤ B + p - (t+f) - o + i + j) (paid : p + z - f ≤ q)
    (hi : B + q ≤ c) (bad : c - t - o + i + j - z < 0) : False := by
  omega

include h4 cap hc F

set_option maxHeartbeats 380000

theorem weighted_lower {r : TwentyFive.Requirement} {T : TwentyFive.Offer}
    (amt : Nat) (ne : (live G univ).Nonempty) (ok : Valid 26 T rho U r)
    (req : TwentyFive.Satisfied G X {r with target := r.target + amt}) :
    let A := live G univ
    let a := fun v => Triple.net T.base.L T.rebate rho U.raw U.clip (flag A v)
      (G.degree v) (bareDegree G v) (highBareContacts G v)
    let b := fun v => TwentyFive.physical G X T r A v (rates 26)
    0 ≤ Band.globalCost T.base.L (Band.heavySet G).card A.card + (∑ v, (b v + a v)) -
      ((T.scale : Int)*r.target + (T.scale : Int)*amt) - 8*(T.outside : Int) +
      T.tri*(r.triCap : Int) + T.odd*(r.oddCap : Int) := by
  intro A a b
  have cost := Triple.ledger_extra G X A T.base.L T.rebate ok.pairsOk ok.marksOk ok.steps
    h4 cap hc F (TwentyFive.live_marked G) ok.priced T.outside ok.spareOk
  have lo := TwentyFive.lower_of_ledger (K:=rates 26) (T:=T) G X a ne req
    ok.useTri ok.useOdd ok.useMiss cost
  simpa only [same_score,Nat.cast_add,mul_add] using lo

omit F in
theorem weighted_upper {r : TwentyFive.Requirement} {T : TwentyFive.Offer}
    (ne : (live G univ).Nonempty) (ok : Valid 26 T rho U r) :
    let A := live G univ
    let b := fun v => TwentyFive.physical G X T r A v (rates 26)
    let g := fun v => b v + adjust 26 T.base.L T.rebate rho U T.scale (flag A v)
      (G.degree v) (bareDegree G v) (highBareContacts G v)
    Band.globalCost T.base.L (Band.heavySet G).card A.card + (∑ v, g v) ≤
      Band.population T.base 26 (Band.heavySet G).card 21 := by
  intro A b g
  have point (v) : g v ≤ Band.localBound T.base (flag A v) (bareDegree G v) := by
    have hd : G.degree v ≤ 13 := by
      simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
    have part := original_partition G v
    exact ok.score_le hd (by omega : bareDegree G v ≤ G.degree v)
      (retention_le G X v) (highBareContacts_le G v) (count_le G X v)
      (actual_eligible G X h4 cap v) (X v).lookup _ (TwentyFive.live_cut G X h4 cap v)
  have core := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (live_minimum_eight ne).1) ok.paidCore
  exact TwentyFive.sum_local G T.base A 21 g hc ok.priced core point

theorem exclude {r : TwentyFive.Requirement} {T : TwentyFive.Offer}
    (ne : (live G univ).Nonempty) (ok : Valid 26 T rho U r)
    (req : TwentyFive.Satisfied G X (raised G r U.tax))
    (z : U.zRate ≠ 0 → zFloor ≤ zTotal G)
    (neg : population 26 T U.zRate r zFloor (Band.heavySet G).card < 0) : False := by
  let A := live G univ
  let b := fun v => TwentyFive.physical G X T r A v (rates 26)
  have lo := weighted_lower G X h4 cap hc F (∑ v, U.tax (G.degree v) (bareDegree G v)) ne ok req
  have hi := weighted_upper G X h4 cap hc ne ok
  have paidSum := total G T.base.L T.rebate rho U T.scale A b zFloor z
  unfold population TwentyFive.population at neg
  simp only [show (rates 26).highs = 26 from rfl] at neg
  exact finish lo paidSum hi neg

#print axioms exclude
end Erdos151.Order67.G11.Extended
