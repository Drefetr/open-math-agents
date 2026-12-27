import LiveTrial
import PairedTerminal

/-! Apply a live offer to a genuine terminal colouring. The two inactive
    prices still apply independently. Only the attached active pairs carry
    the live labels and the charges for lost edges. -/
namespace Erdos151.PriceCheck.Paired.Live
open Erdos151.Cap19 (Bounds)
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {M : Model} {G : SimpleGraph (Fin M.n)} {T : Finset (Fin M.n)} {z : Fin M.n}
  {D : Fin M.n → Finset (Fin M.n)} {k : ℕ} {p a U m : ℤ}
  {d : Offer} {l : Bounds} {r : Rates}

set_option maxHeartbeats 1600000 in
theorem terminal (floor : ChildFloor M) (s : Series M.C M.q M.beta G T z D univ k p)
    (L : Ledger M.C M.q M.beta G (T.erase z) k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G M.C) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (low : ∀ y ∈ liveSet G T, -m ≤ adaptiveScore M.C G T y)
    (fit : Fits M d r (supportSize G) k m l) :
    let t := Trial.record G T z D (fun i => graphDegree (side (untrimmed good) i));
    -(d.b.paid:ℤ)*(graphWidth G-p-2*a) - d.b.inactive*(loadOn G univ (univ \ activeSet G)-U) +
        r.bonus M ≤
      2*((M.n-supportSize G:ℕ):ℤ)*l.d0 + 2*((supportSize G-(k+1):ℕ):ℤ)*l.d1 +
      (∑ y ∈ T.erase z ∩ activeSet G, d.cost (cutRow G y)) +
      r.final (t.e z) + (d.crossing:ℤ)*t.seven.crossing + (d.b.paid:ℤ)*t.seven.slack2 := by
  intro t
  let v := fun i => graphDegree (side (untrimmed good) i)
  let debit := fun y => reward d r (cutRow G y) (degrees v y) (label G T z y)
  have pairs := terminalBy (d:=d) (l:=l) floor s L cap good fit.idle (fun y => -debit y)
    (fun y hy on hi hj w => by
      have step := fit.pair _ on (v false y) (v true y) hi hj w _
        (valid_record (M:=M) s h4 good low y hy)
      exact (le_sub_iff_add_le.mpr step).trans_eq (sub_eq_add_neg ..))
  have pay := payment (budget_record (M:=M) s h4 good) d r
  have total : (∑ y ∈ T.erase z ∩ activeSet G, debit y) + r.final (t.e z) +
      (d.crossing:ℤ)*t.seven.crossing + (d.b.paid:ℤ)*t.seven.slack2 ≥ r.bonus M := by
    simp only [debit,reward,sum_add_distrib,sum_sub_distrib,← mul_sum,Rates.final]
    simpa only [one_mul,mul_one] using pay
  rw [sum_neg_distrib] at pairs
  omega

#print axioms terminal
end
end Erdos151.PriceCheck.Paired.Live
