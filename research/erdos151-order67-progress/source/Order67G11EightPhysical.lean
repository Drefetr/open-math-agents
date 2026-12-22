import Order67G11EightReserve

/-! The comparison with an incidence charge for pure roots.
The physical ledger is valid for every balanced plan. -/
namespace Erdos151.Order67.G11.Eight
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open Extended (zTotal)
open Double (rates actual_eligible)
open scoped Classical

variable {rho zFloor zRate : Nat} {P : Plan} {m : Fin 67 → Nat} (G : SimpleGraph (Fin 67))
    (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) (F : Triple.Funds G X m Extended.rawPlus P.boost)

private theorem finish {B p q c z t f o i j : Int}
    (lo : 0 ≤ B + p - (t+f) - o + i + j) (paid : p + z - f ≤ q)
    (hi : B + q ≤ c) (bad : c - t - o + i + j - z < 0) : False := by
  omega

include h4 cap hc F

set_option maxHeartbeats 560000

theorem weighted_lower {r : TwentyFive.Requirement} {T : TwentyFive.Offer}
    (amt : Nat) (ne : (live G univ).Nonempty) (ok : Passed 26 T rho zRate P r)
    (paid : Settled G X T.base.L T.rebate P rho)
    (req : TwentyFive.Satisfied G X {r with target := r.target + amt}) :
    let A := live G univ
    let a := fun v => net T rho P (flag A v)
      (G.degree v) (bareDegree G v) (highBareContacts G v)
    let b := fun v => TwentyFive.physical G X T r A v (rates 26)
    0 ≤ Band.globalCost T.base.L (Band.heavySet G).card A.card + (∑ v, (b v + a v)) -
      ((T.scale : Int)*r.target + (T.scale : Int)*amt) - 8*(T.outside : Int) +
      T.tri*(r.triCap : Int) + T.odd*(r.oddCap : Int) := by
  intro A a b
  let add v := P.bonus T.base.L rho (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v)
  have cost := Triple.ledger_residual G X A T.base.L T.rebate paid.1 ok.marksOk ok.steps
    h4 cap hc F (TwentyFive.live_marked G) ok.priced add
      paid.2 T.outside ok.spareOk
  have lo := TwentyFive.lower_of_ledger (K:=rates 26) (T:=T) G X a ne req
    ok.useTri ok.useOdd ok.useMiss cost
  simpa only [Extended.same_score,Nat.cast_add,mul_add,b,A] using lo

omit F in
theorem weighted_upper {r : TwentyFive.Requirement} {T : TwentyFive.Offer}
    (ne : (live G univ).Nonempty) (ok : Passed 26 T rho zRate P r) :
    let A := live G univ
    let b := fun v => TwentyFive.physical G X T r A v (rates 26)
    let g := fun v => b v + adjust 26 T rho zRate P (flag A v)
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
    (ne : (live G univ).Nonempty) (ok : Passed 26 T rho zRate P r)
    (paid : Settled G X T.base.L T.rebate P rho)
    (req : TwentyFive.Satisfied G X (assessment G r P.tax))
    (z : zFloor ≤ zTotal G)
    (neg : Extended.population 26 T zRate r zFloor (Band.heavySet G).card < 0)
    (balanced : Balanced G P) : False := by
  let A := live G univ
  let b := fun v => TwentyFive.physical G X T r A v (rates 26)
  have lo := weighted_lower G X h4 cap hc F (assess G P.tax) ne ok paid req
  have hi := weighted_upper G X h4 cap hc ne ok
  have paidSum := total G T rho zRate P b zFloor z balanced
  unfold Extended.population TwentyFive.population at neg
  simp only [show (rates 26).highs = 26 from rfl] at neg
  exact finish lo paidSum hi neg

#print axioms exclude
end Erdos151.Order67.G11.Eight
