import ComponentPrices
import ExcessTerminal

/-! Pay all component rewards against a single shared slack.
    The sum over deleted vertices includes the last vertex exactly once. -/
namespace Erdos151.PriceCheck.Paired.Live.Components
open Erdos151.Cap19 (Bounds)
open Erdos151.Adaptive Erdos151.Adaptive.Intrinsic
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {M : Model} {G : SimpleGraph (Fin M.n)} {T : Finset (Fin M.n)} {z : Fin M.n}
  {D : Fin M.n → Finset (Fin M.n)} {k : ℕ} {p a U m : ℤ}
  {d : Offer} {l : Bounds} {w : Prices}

set_option maxHeartbeats 1400000 in
theorem funding (cs : List Charge) (s : Series M.C M.q M.beta G T z D univ k p)
    (h4 : G.CliqueFree 4) {c} (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let t := Trial.record G T z D v
    0 ≤ (∑ y ∈ T.erase z ∩ activeSet G,
        extraGain cs (cutRow G y) (degrees v y) (label G T z y)) +
      (share cs:ℤ)*t.seven.slack2 + ∑ x ∈ univ \ T.erase z, extraO cs (t.e x) := by
  induction cs with
  | nil => simp [extraGain,share,extraO]
  | cons c cs ih =>
    have step := mul_le_mul_of_nonneg_left (component_record (M:=M) c.threshold s h4 good)
      (Int.natCast_nonneg c.rate)
    simp only [extraGain,share,extraO,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,sum_add_distrib,← mul_sum] at ih ⊢
    linear_combination ih + step

set_option maxHeartbeats 2000000 in
theorem terminal (floor : ChildFloor M) (s : Series M.C M.q M.beta G T z D univ k p)
    (L : Ledger M.C M.q M.beta G (T.erase z) k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G M.C) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (low : ∀ y ∈ liveSet G T, -m ≤ adaptiveScore M.C G T y)
    (fit : Fits M d w (supportSize G) k m l) :
    let r := w.base.rule M m
    let t := Trial.record G T z D (fun i => graphDegree (side (untrimmed good) i));
    -(d.b.paid:ℤ)*(graphWidth G-p-2*a) - d.b.inactive*(loadOn G univ (univ \ activeSet G)-U) +
        r.bonus M ≤
      2*((M.n-supportSize G:ℕ):ℤ)*l.d0 + 2*((supportSize G-(k+1):ℕ):ℤ)*l.d1 +
      (∑ y ∈ T.erase z ∩ activeSet G, d.cost (cutRow G y)) +
      r.final (t.e z) + (∑ x ∈ univ \ T.erase z, extraO w.charges (t.e x)) +
      (d.crossing:ℤ)*t.seven.crossing + (d.b.paid:ℤ)*t.seven.slack2 := by
  intro r t
  let v := fun i => graphDegree (side (untrimmed good) i)
  have old : r.paid M (w.reduced d) G T z D v := by
    unfold r
    rw [Excess.Prices.rule]
    split
    · rename_i small
      exact Excess.strong_record (M:=M) w.base _ s h4 good (m:=m) ⟨small,low⟩
    · exact paid_record (M:=M) w.base.base.base.base.base.base _ s h4 good
  let debit := fun y => w.reward M m d (cutRow G y) (degrees v y) (label G T z y)
  have pairs := terminalBy (d:=d) (l:=l) floor s L cap good fit.idle (fun y => -debit y)
    (fun y hy on hi hj width => by
      have step := fit.pair _ on (v false y) (v true y) hi hj width _
        (valid_record (M:=M) s h4 good low y hy)
      exact (le_sub_iff_add_le.mpr step).trans_eq (sub_eq_add_neg ..))
  have add := funding (M:=M) w.charges s h4 good
  have eq := credit fit.funded t.seven.slack2
  unfold Rule.paid at old
  rw [sum_neg_distrib] at pairs
  simp only [debit,Prices.reward,sum_add_distrib] at pairs
  dsimp only [r,t,v,Prices.reduced] at add old eq pairs ⊢
  omega

#print axioms funding
#print axioms terminal
end
end Erdos151.PriceCheck.Paired.Live.Components
