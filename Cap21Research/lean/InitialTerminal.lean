import FourBound
import InitialBound
import InitialPrices
import ComponentTerminal

/-! Charge the new initial-link inequality alongside the component
    prices. The same slack pays both and the seven-neighbour deficit. -/
namespace Erdos151.PriceCheck.Paired.Live.Initial
open Components (extraO extraGain)
open Erdos151.Cap19 (Bounds)
open Erdos151.Adaptive Erdos151.Adaptive.Intrinsic
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {M : Model} {G : SimpleGraph (Fin M.n)} {T : Finset (Fin M.n)} {z : Fin M.n}
  {D : Fin M.n → Finset (Fin M.n)} {k : ℕ} {p a U m : ℤ}
  {d : Offer} {l : Bounds} {w : Prices}

theorem initial_record (s : Series M.C M.q M.beta G T z D univ k p)
    (h4 : G.CliqueFree 4) {c} (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let t := Trial.record G T z D v
    0 ≤ (∑ y ∈ T.erase z ∩ activeSet G,
        gain (cutRow G y) (degrees v y) (label G T z y)) + 5*t.seven.slack2 := by
  intro v t
  obtain ⟨U,u,count,loss,outside⟩ := Components.component_rows (M:=M) s good
  have bound := (Component.initial_link_bound h4 u s).1
  have slack : t.seven.slack2 = _ := Trial.slack_record s good
  dsimp only [v] at count loss outside ⊢
  simp only [gain,sum_sub_distrib,sum_add_distrib,← mul_sum,count,loss,slack]
  omega

theorem cross_record (r : Threshold) (s : Series M.C M.q M.beta G T z D univ k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G M.C) (small : M.C ≤ 23)
    {c} (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let t := Trial.record G T z D v
    0 ≤ (∑ y ∈ T.erase z ∩ activeSet G,
        crossingGain r (cutRow G y) (degrees v y) (label G T z y)) +
      ((r.val:ℤ)+4)*t.seven.slack2 + ∑ x ∈ univ \ T.erase z, crossOver r (t.e x) := by
  intro v t
  obtain ⟨U,u,_,loss,outside⟩ := Components.component_rows (M:=M) s good
  have bound := Component.four_bound (M:=(r.val:ℤ)) h4 cap small (by omega) u s
  dsimp only at bound
  have slack : t.seven.slack2 = _ := Trial.slack_record s good
  have over_eq (x) : crossOver r (t.e x) = 8*max 0 (8+extraAt G (D x) x-r.val) := rfl
  have box := mul_le_mul_of_nonneg_left outside (Int.natCast_nonneg r.val)
  dsimp only [v] at loss outside ⊢
  simp only [crossingGain,sum_sub_distrib,← mul_sum,loss,slack,over_eq]
  linarith only [bound,box]

set_option maxHeartbeats 1400000 in
theorem funding (cs : List Fee) (s : Series M.C M.q M.beta G T z D univ k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G M.C) (small : M.C ≤ 23)
    {c} (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let t := Trial.record G T z D v
    0 ≤ (∑ y ∈ T.erase z ∩ activeSet G,
        bonuses cs (cutRow G y) (degrees v y) (label G T z y)) +
      (reserve cs:ℤ)*t.seven.slack2 + ∑ x ∈ univ \ T.erase z, overflows cs (t.e x) := by
  induction cs with
  | nil => simp [bonuses,reserve,overflows]
  | cons c cs ih =>
    have step := mul_le_mul_of_nonneg_left (cross_record (M:=M) c.threshold s h4 cap small good)
      (Int.natCast_nonneg c.rate)
    simp only [bonuses,reserve,overflows,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,sum_add_distrib,← mul_sum] at ih ⊢
    linear_combination ih + step

set_option maxHeartbeats 2000000 in
theorem terminal (floor : ChildFloor M) (s : Series M.C M.q M.beta G T z D univ k p)
    (L : Ledger M.C M.q M.beta G (T.erase z) k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G M.C) (small : M.C ≤ 23) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (low : ∀ y ∈ liveSet G T, -m ≤ adaptiveScore M.C G T y)
    (fit : Fits M d w (supportSize G) k m l) :
    let r := w.base.base.rule M m
    let t := Trial.record G T z D (fun i => graphDegree (side (untrimmed good) i));
    -(d.b.paid:ℤ)*(graphWidth G-p-2*a) - d.b.inactive*(loadOn G univ (univ \ activeSet G)-U) +
        r.bonus M ≤
      2*((M.n-supportSize G:ℕ):ℤ)*l.d0 + 2*((supportSize G-(k+1):ℕ):ℤ)*l.d1 +
      (∑ y ∈ T.erase z ∩ activeSet G, d.cost (cutRow G y)) +
      r.final (t.e z) + (∑ x ∈ univ \ T.erase z, extraO w.base.charges (t.e x)) +
      (∑ x ∈ univ \ T.erase z, overflows w.fees (t.e x)) +
      (d.crossing:ℤ)*t.seven.crossing + (d.b.paid:ℤ)*t.seven.slack2 := by
  intro r t
  let v := fun i => graphDegree (side (untrimmed good) i)
  have old : r.paid M (w.reduced d) G T z D v := by
    unfold r
    rw [Excess.Prices.rule]
    split
    · rename_i small
      exact Excess.strong_record (M:=M) w.base.base _ s h4 good (m:=m) ⟨small,low⟩
    · exact paid_record (M:=M) w.base.base.base.base.base.base.base _ s h4 good
  let debit := fun y => (w.rule M m).reward d (cutRow G y) (degrees v y) (label G T z y)
  have pairs := terminalBy (d:=d) (l:=l) floor s L cap good fit.idle (fun y => -debit y)
    (fun y hy on hi hj width => by
      have step := fit.pair _ on (v false y) (v true y) hi hj width _
        (valid_record (M:=M) s h4 good low y hy)
      exact (le_sub_iff_add_le.mpr step).trans_eq (sub_eq_add_neg ..))
  have links := mul_le_mul_of_nonneg_left (initial_record (M:=M) s h4 good)
    (Int.natCast_nonneg w.rate)
  rw [mul_zero,mul_add] at links
  have add := Components.funding (M:=M) w.base.charges s h4 good
  have fees := funding (M:=M) w.fees s h4 cap small good
  have eq := credit fit.funded t.seven.slack2
  unfold Rule.paid at old
  rw [sum_neg_distrib] at pairs
  simp only [debit,Prices.rule,Prices.combine,sum_add_distrib,← mul_sum] at pairs
  dsimp only [r,t,v,Prices.reduced] at links fees add old eq pairs ⊢
  omega

#print axioms initial_record
#print axioms cross_record
#print axioms funding
#print axioms terminal
end
end Erdos151.PriceCheck.Paired.Live.Initial
