import StagePrices
import StageBound
import NineTerminal

/-! The new payment itself is cap-independent. The complete terminal
    estimate retains the hypotheses of the earlier crossing prices. -/
namespace Erdos151.PriceCheck.Paired.Live.Stage
open Components (extraO)
open Erdos151.Cap19 (Bounds)
open Erdos151.Adaptive Erdos151.Adaptive.Intrinsic
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {M : Model} {G : SimpleGraph (Fin M.n)} {T : Finset (Fin M.n)} {z : Fin M.n}
  {D : Fin M.n → Finset (Fin M.n)} {k : ℕ} {p a U m : ℤ}
  {d : Offer} {l : Bounds} {w : Prices}

theorem stage_record (auto : Bool) (s : Series M.C M.q M.beta G T z D univ k p)
    (h4 : G.CliqueFree 4)
    {c} (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let t := Trial.record G T z D v
    0 ≤ (∑ y ∈ T.erase z ∩ activeSet G,
        gain auto (cutRow G y) (degrees v y) (label G T z y)) + 10*t.seven.slack2 := by
  intro v t
  have off (x d l) : chosen auto x d l = true → l.onSet = 0 :=
    fun h => of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  obtain ⟨U,u,size,count,loss,outside⟩ := Nine.survivor_selection (M:=M) (chosen auto) off s good
  have bound := Component.survivor_link_bound h4 u s
  have slack : t.seven.slack2 = _ := Trial.slack_record s good
  dsimp only [v] at size count loss outside ⊢
  simp only [gain,sum_sub_distrib,sum_add_distrib,← mul_sum,size,count,loss,slack]
  dsimp only at bound
  linarith only [bound,outside]

set_option maxHeartbeats 1400000 in
theorem funding (cs : List Fee) (s : Series M.C M.q M.beta G T z D univ k p)
    (h4 : G.CliqueFree 4)
    {c} (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let t := Trial.record G T z D v
    0 ≤ (∑ y ∈ T.erase z ∩ activeSet G,
        bonuses cs (cutRow G y) (degrees v y) (label G T z y)) +
      (reserve cs:ℤ)*t.seven.slack2 := by
  induction cs with
  | nil => simp [bonuses,reserve]
  | cons c cs ih =>
    have step := mul_le_mul_of_nonneg_left (stage_record (M:=M) c.test s h4 good)
      (Int.natCast_nonneg c.rate)
    simp only [bonuses,reserve,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,sum_add_distrib,← mul_sum] at ih ⊢
    linear_combination ih + step

set_option maxHeartbeats 2000000 in
theorem terminal (floor : ChildFloor M) (s : Series M.C M.q M.beta G T z D univ k p)
    (L : Ledger M.C M.q M.beta G (T.erase z) k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G M.C) (small : M.C ≤ 23) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (low : ∀ y ∈ liveSet G T, -m ≤ adaptiveScore M.C G T y)
    (fit : Fits M d w (supportSize G) k m l) :
    let r := w.base.base.base.base.base.rule M m
    let t := Trial.record G T z D (fun i => graphDegree (side (untrimmed good) i));
    -(d.b.paid:ℤ)*(graphWidth G-p-2*a) - d.b.inactive*(loadOn G univ (univ \ activeSet G)-U) +
        r.bonus M ≤
      2*((M.n-supportSize G:ℕ):ℤ)*l.d0 + 2*((supportSize G-(k+1):ℕ):ℤ)*l.d1 +
      (∑ y ∈ T.erase z ∩ activeSet G, d.cost (cutRow G y)) +
      r.final (t.e z) + (∑ x ∈ univ \ T.erase z, extraO w.base.base.base.base.charges (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Initial.overflows w.base.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Five.overflows w.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Nine.overflows w.base.fees (t.e x)) +
      (d.crossing:ℤ)*t.seven.crossing + (d.b.paid:ℤ)*t.seven.slack2 := by
  intro r t
  let v := fun i => graphDegree (side (untrimmed good) i)
  have old : r.paid M (w.base.base.base.reduced (w.base.base.reduced (w.base.reduced (w.reduced d)))) G T z D v := by
    unfold r
    rw [Excess.Prices.rule]
    split
    · rename_i small
      exact Excess.strong_record (M:=M) w.base.base.base.base.base _ s h4 good (m:=m) ⟨small,low⟩
    · exact paid_record (M:=M) w.base.base.base.base.base.base.base.base.base.base _ s h4 good
  let debit := fun y => (w.rule M m).reward d (cutRow G y) (degrees v y) (label G T z y)
  have pairs := terminalBy (d:=d) (l:=l) floor s L cap good fit.idle (fun y => -debit y)
    (fun y hy on hi hj width => by
      have step := fit.pair _ on (v false y) (v true y) hi hj width _
        (valid_record (M:=M) s h4 good low y hy)
      exact (le_sub_iff_add_le.mpr step).trans_eq (sub_eq_add_neg ..))
  have links := mul_le_mul_of_nonneg_left (Initial.initial_record (M:=M) s h4 good)
    (Int.natCast_nonneg w.base.base.base.rate)
  rw [mul_zero,mul_add] at links
  have add := Components.funding (M:=M) w.base.base.base.base.charges s h4 good
  have nine := Nine.funding (M:=M) w.base.fees s h4 good
  have fees := funding (M:=M) w.fees s h4 good
  have five := Five.funding (M:=M) w.base.base.fees s h4 cap small good
  have four := Initial.funding (M:=M) w.base.base.base.fees s h4 cap small good
  obtain ⟨budget,eq⟩ := credit fit.funded t.seven.slack2
  obtain ⟨nextBudget,neq⟩ := Nine.credit budget t.seven.slack2
  obtain ⟨oldBudget,feq⟩ := Five.credit nextBudget t.seven.slack2
  have prior := Initial.credit oldBudget t.seven.slack2
  unfold Rule.paid at old
  rw [sum_neg_distrib] at pairs
  simp only [debit,Prices.rule,Prices.combine,Nine.Prices.combine,Five.Prices.combine,Initial.Prices.combine,sum_add_distrib,← mul_sum] at pairs
  dsimp only [r,t,v,Prices.reduced,Nine.Prices.reduced,Five.Prices.reduced,Initial.Prices.reduced] at nine neq five feq links four fees add old eq prior pairs ⊢
  omega

#print axioms stage_record
#print axioms funding
#print axioms terminal
end
end Erdos151.PriceCheck.Paired.Live.Stage
