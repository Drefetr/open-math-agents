import FrontierUpper

/-! Eliminate an actual deletion ledger in the indicated cell. -/
namespace Erdos151.Cap21.Limit.Frontier
open Erdos151.Adaptive Erdos151.PriceCheck
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {G : SimpleGraph (Fin 177)} {T : Finset (Fin 177)} {z : Fin 177}
  {D : Fin 177 → Finset (Fin 177)} {p a U : ℤ}

set_option maxHeartbeats 3400000 in
theorem exclude (cert : Certified) (s : Series 21 20 16 G T z D univ 35 p)
    (L : Ledger 21 20 16 G (T.erase z) 35 p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (sz : supportSize G = 94)
    (low : ∀ y ∈ liveSet G T, -(-20) ≤ adaptiveScore 21 G T y)
    (pre : ∀ y ∈ univ \ T, -20 ≤ peakAt 21 G D y) (last : peakAt 21 G D z ≤ -20) :
    False := by
  let v := fun i => graphDegree (PaidDeletion.side (untrimmed good) i)
  let t := Trial.record G T z D v
  have bot := lower (m:=-20) s L h4 cap low extended rfl
  rw [sz] at bot
  have child : PriceCheck.Paired.ChildFloor P := Cap21.Paired.child 177
  obtain ⟨deg,fees⟩ := terminal (M:=P) child s L cap good offer
  have top := upper cert s h4 cap good sz low pre last deg
  have pay := payment s h4 good (by simpa using low)
  have split : 9764928*(2*a) = 9764928*t.seven.slack2 +
      (∑ y ∈ univ \ T.erase z, offer.fee (cutRow G y)) := by
    rw [Cap21.Paired.splitCredit s L,show t.seven.slack2 = _ from Trial.slack_record s good]
    simp only [PriceCheck.Paired.Offer.fee,← mul_sum,show offer.b.paid = 9764928 from rfl]
    push_cast
    ring
  have cross : (∑ y ∈ univ \ T.erase z, (2*into (bare G) (D y) y -
      into (bare G) univ y - into (bare G) (univ \ liveSet G univ) y)) = t.seven.crossing := by
    simp only [← row_b179,← row_h179]
    rw [s.bareCrossing,show t.seven.crossing = _ from Trial.crossing_record s _]
  rw [cross,show extended.target 94 35 (-20) = P.target offer.b 94 35 (-20) from rfl] at bot
  have strict : P.total limits 94 35 < P.target offer.b 94 35 (-20) + bonus := by
    rw [totals.1,totals.2]; decide
  dsimp only [t,v] at bot split
  simp only [show extended.paid = 9764928 from rfl,show extended.crossing = 15194633 from rfl,
    show extended.f = offer.b.f from rfl,show extended.inactive = offer.b.inactive from rfl] at bot
  simp only [show offer.b.paid = 9764928 from rfl] at fees
  unfold correction at top
  push_cast at bot fees
  dsimp only at top pay
  change -9764928*(graphWidth G-p-2*a) - offer.b.inactive*(loadOn G univ (univ \ activeSet G)-U) ≤
    (∑ y ∈ univ \ activeSet G, (P.line offer.b 35 false (v false y) + P.line offer.b 35 false (v true y))) +
    (∑ y ∈ T.erase z ∩ activeSet G, (P.line offer.b 35 true (v false y) + P.line offer.b 35 true (v true y))) at fees
  dsimp only [v] at fees
  linarith only [bot,fees,top,pay,split,strict]

#print axioms exclude
end
end Erdos151.Cap21.Limit.Frontier
