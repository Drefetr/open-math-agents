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
theorem terminalRule {r : Rule} (floor : ChildFloor M) (s : Series M.C M.q M.beta G T z D univ k p)
    (L : Ledger M.C M.q M.beta G (T.erase z) k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G M.C) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (low : ∀ y ∈ liveSet G T, -m ≤ adaptiveScore M.C G T y)
    (fit : Priced M d r (supportSize G) k m l)
    (paid : let v := fun i => graphDegree (side (untrimmed good) i)
            let t := Trial.record G T z D v
            r.bonus M ≤
              (∑ y ∈ T.erase z ∩ activeSet G,
                r.reward d (cutRow G y) (degrees v y) (label G T z y)) +
              r.final (t.e z) + (d.crossing:ℤ)*t.seven.crossing + (d.b.paid:ℤ)*t.seven.slack2) :
    let t := Trial.record G T z D (fun i => graphDegree (side (untrimmed good) i));
    -(d.b.paid:ℤ)*(graphWidth G-p-2*a) - d.b.inactive*(loadOn G univ (univ \ activeSet G)-U) +
        r.bonus M ≤
      2*((M.n-supportSize G:ℕ):ℤ)*l.d0 + 2*((supportSize G-(k+1):ℕ):ℤ)*l.d1 +
      (∑ y ∈ T.erase z ∩ activeSet G, d.cost (cutRow G y)) +
      r.final (t.e z) + (d.crossing:ℤ)*t.seven.crossing + (d.b.paid:ℤ)*t.seven.slack2 := by
  intro t
  let v := fun i => graphDegree (side (untrimmed good) i)
  let debit := fun y => r.reward d (cutRow G y) (degrees v y) (label G T z y)
  have pairs := terminalBy (d:=d) (l:=l) floor s L cap good fit.idle (fun y => -debit y)
    (fun y hy on hi hj w => by
      have step := fit.pair _ on (v false y) (v true y) hi hj w _
        (valid_record (M:=M) s h4 good low y hy)
      exact (le_sub_iff_add_le.mpr step).trans_eq (sub_eq_add_neg ..))
  dsimp only at paid
  rw [sum_neg_distrib] at pairs
  dsimp only [debit,v] at pairs
  dsimp only [t]
  omega

theorem paid_record (r : Rates) (d : Offer)
    (s : Series M.C M.q M.beta G T z D univ k p) (h4 : G.CliqueFree 4) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let t := Trial.record G T z D v
    r.bonus M ≤
      (∑ y ∈ T.erase z ∩ activeSet G,
        reward d r (cutRow G y) (degrees v y) (label G T z y)) +
      r.final (t.e z) + (d.crossing:ℤ)*t.seven.crossing + (d.b.paid:ℤ)*t.seven.slack2 := by
  intro v t
  have pay := payment (budget_record (M:=M) s h4 good) d r
  simp only [reward,sum_add_distrib,sum_sub_distrib,← mul_sum,Rates.final]
  simpa only [one_mul,mul_one] using pay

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
  exact terminalRule (r:=r.rule) floor s L h4 cap good low fit (paid_record (M:=M) r d s h4 good)

#print axioms terminalRule
#print axioms terminal
end
end Erdos151.PriceCheck.Paired.Live
