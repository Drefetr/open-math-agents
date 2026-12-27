import ForkTrial
import StageTerminal

/-! The new payment itself is cap-independent. The complete terminal
    estimate retains the hypotheses of the earlier crossing prices. -/
namespace Erdos151.PriceCheck.Paired.Live.Fork
open Layers (actual coupled)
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

/-- Choose an offer for the actual count, without replacing a scalar
    certificate at a cell where it already works. -/
theorem select (cell : Cell M (supportSize G) k m)
    (s : Series M.C M.q M.beta G T z D univ k p)
    {c} (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    ∃ d w l, Fits (actual G T z D v) (supports (counts G T z D v)) M d w (supportSize G) k m l :=
  cell _ (coupled (M:=M) s good) _

set_option maxHeartbeats 3000000 in
theorem terminalWith (extra : CutRow → ℤ → Label → ℤ)
    (floor : ChildFloor M) (s : Series M.C M.q M.beta G T z D univ k p)
    (L : Ledger M.C M.q M.beta G (T.erase z) k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G M.C) (small : M.C ≤ 23) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (low : ∀ y ∈ liveSet G T, -m ≤ adaptiveScore M.C G T y)
    (funded : w.required ≤ d.b.paid)
    (idle : ∀ i : ℕ, i ≤ M.C → M.line d.b k false i ≤ l.d0)
    (pair : let v := fun i => graphDegree (side (untrimmed good) i)
            let r := w.rule (actual G T z D v) (supports (counts G T z D v)) M m
            ∀ x : CutRow, x.live = true → ∀ i j : ℕ, i ≤ M.C → j ≤ M.C → (i:ℤ)+j ≤ x.width →
              ∀ u, Valid (m+2*M.width) x ((i:ℤ)+j) u →
              M.line d.b k true i + M.line d.b k true j + r.reward d x ((i:ℤ)+j) u + extra x ((i:ℤ)+j) u ≤
                2*l.d1 + d.cost x) :
    let b := actual G T z D (fun i => graphDegree (side (untrimmed good) i))
    let f := supports (counts G T z D (fun i => graphDegree (side (untrimmed good) i)))
    let r := w.base.base.base.base.base.base.base.base.rule M m
    let t := Trial.record G T z D (fun i => graphDegree (side (untrimmed good) i));
    -(d.b.paid:ℤ)*(graphWidth G-p-2*a) - d.b.inactive*(loadOn G univ (univ \ activeSet G)-U) +
        r.bonus M + Layers.targets b w.base.base.fees + Shared.targets b w.base.fees + targets b f w.fees +
          (∑ y ∈ T.erase z ∩ activeSet G, extra (cutRow G y)
            (degrees (fun i => graphDegree (side (untrimmed good) i)) y) (label G T z y)) ≤
      2*((M.n-supportSize G:ℕ):ℤ)*l.d0 + 2*((supportSize G-(k+1):ℕ):ℤ)*l.d1 +
      (∑ y ∈ T.erase z ∩ activeSet G, d.cost (cutRow G y)) +
      r.final (t.e z) + (∑ x ∈ univ \ T.erase z, extraO w.base.base.base.base.base.base.base.charges (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Initial.overflows w.base.base.base.base.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Five.overflows w.base.base.base.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Nine.overflows w.base.base.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Layers.overflows w.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Shared.overflows w.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, overflows f w.fees (t.e x)) +
      (d.crossing:ℤ)*t.seven.crossing + (d.b.paid:ℤ)*t.seven.slack2 := by
  intro b f r t
  let v := fun i => graphDegree (side (untrimmed good) i)
  have old : r.paid M (w.base.base.base.base.base.base.reduced (w.base.base.base.base.base.reduced (w.base.base.base.base.reduced (w.base.base.base.reduced (w.base.base.reduced (w.base.reduced (w.reduced d))))))) G T z D v := by
    unfold r
    rw [Excess.Prices.rule]
    split
    · rename_i small
      exact Excess.strong_record (M:=M) w.base.base.base.base.base.base.base.base _ s h4 good (m:=m) ⟨small,low⟩
    · exact paid_record (M:=M) w.base.base.base.base.base.base.base.base.base.base.base.base.base _ s h4 good
  let debit := fun y => (w.rule b f M m).reward d (cutRow G y) (degrees v y) (label G T z y) +
    extra (cutRow G y) (degrees v y) (label G T z y)
  have pairs := terminalBy (d:=d) (l:=l) floor s L cap good idle (fun y => -debit y)
    (fun y hy on hi hj width => by
      have step := pair _ on (v false y) (v true y) hi hj width _
        (valid_record (M:=M) s h4 good low y hy)
      rw [add_assoc] at step
      exact (le_sub_iff_add_le.mpr step).trans_eq (sub_eq_add_neg ..))
  have links := mul_le_mul_of_nonneg_left (Initial.initial_record (M:=M) s h4 good)
    (Int.natCast_nonneg w.base.base.base.base.base.base.rate)
  rw [mul_zero,mul_add] at links
  have add := Components.funding (M:=M) w.base.base.base.base.base.base.base.charges s h4 good
  have nine := Nine.funding (M:=M) w.base.base.base.base.fees s h4 good
  have stage := Stage.funding (M:=M) w.base.base.base.fees s h4 good
  have oldFees := Layers.funding (M:=M) w.base.base.fees s h4 good
  have sharedFees := Shared.funding (M:=M) w.base.fees s h4 good
  have fees := funding (M:=M) w.fees s h4 good
  have five := Five.funding (M:=M) w.base.base.base.base.base.fees s h4 cap small good
  have four := Initial.funding (M:=M) w.base.base.base.base.base.base.fees s h4 cap small good
  obtain ⟨rem,extraFork⟩ := credit funded t.seven.slack2
  obtain ⟨remaining,extraShared⟩ := Shared.credit rem t.seven.slack2
  obtain ⟨budget,eq⟩ := Layers.credit remaining t.seven.slack2
  obtain ⟨stageBudget,seq⟩ := Stage.credit budget t.seven.slack2
  obtain ⟨nextBudget,neq⟩ := Nine.credit stageBudget t.seven.slack2
  obtain ⟨oldBudget,feq⟩ := Five.credit nextBudget t.seven.slack2
  have prior := Initial.credit oldBudget t.seven.slack2
  unfold Rule.paid at old
  rw [sum_neg_distrib] at pairs
  simp only [debit,Prices.rule,Prices.combine,Shared.Prices.combine,Layers.Prices.combine,Stage.Prices.combine,Nine.Prices.combine,Five.Prices.combine,Initial.Prices.combine,sum_add_distrib,← mul_sum] at pairs
  dsimp only [b,f,r,t,v,Prices.reduced,Shared.Prices.reduced,Layers.Prices.reduced,Stage.Prices.reduced,Nine.Prices.reduced,Five.Prices.reduced,Initial.Prices.reduced] at extraFork sharedFees extraShared oldFees stage seq nine neq five feq links four fees add old eq prior pairs ⊢
  omega

theorem terminalOf
    (floor : ChildFloor M) (s : Series M.C M.q M.beta G T z D univ k p)
    (L : Ledger M.C M.q M.beta G (T.erase z) k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G M.C) (small : M.C ≤ 23) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (low : ∀ y ∈ liveSet G T, -m ≤ adaptiveScore M.C G T y)
    (funded : w.required ≤ d.b.paid)
    (idle : ∀ i : ℕ, i ≤ M.C → M.line d.b k false i ≤ l.d0)
    (pair : let v := fun i => graphDegree (side (untrimmed good) i)
            let r := w.rule (actual G T z D v) (supports (counts G T z D v)) M m
            ∀ x : CutRow, x.live = true → ∀ i j : ℕ, i ≤ M.C → j ≤ M.C → (i:ℤ)+j ≤ x.width →
              ∀ u, Valid (m+2*M.width) x ((i:ℤ)+j) u →
              M.line d.b k true i + M.line d.b k true j + r.reward d x ((i:ℤ)+j) u ≤
                2*l.d1 + d.cost x) :
    let b := actual G T z D (fun i => graphDegree (side (untrimmed good) i))
    let f := supports (counts G T z D (fun i => graphDegree (side (untrimmed good) i)))
    let r := w.base.base.base.base.base.base.base.base.rule M m
    let t := Trial.record G T z D (fun i => graphDegree (side (untrimmed good) i));
    -(d.b.paid:ℤ)*(graphWidth G-p-2*a) - d.b.inactive*(loadOn G univ (univ \ activeSet G)-U) +
        r.bonus M + Layers.targets b w.base.base.fees + Shared.targets b w.base.fees + targets b f w.fees ≤
      2*((M.n-supportSize G:ℕ):ℤ)*l.d0 + 2*((supportSize G-(k+1):ℕ):ℤ)*l.d1 +
      (∑ y ∈ T.erase z ∩ activeSet G, d.cost (cutRow G y)) +
      r.final (t.e z) + (∑ x ∈ univ \ T.erase z, extraO w.base.base.base.base.base.base.base.charges (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Initial.overflows w.base.base.base.base.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Five.overflows w.base.base.base.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Nine.overflows w.base.base.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Layers.overflows w.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Shared.overflows w.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, overflows f w.fees (t.e x)) +
      (d.crossing:ℤ)*t.seven.crossing + (d.b.paid:ℤ)*t.seven.slack2 := by
  have h := terminalWith (M:=M) (d:=d) (w:=w) (m:=m) (l:=l) (fun _ _ _ => 0)
    floor s L h4 cap small good low funded idle (by simpa only [add_zero] using pair)
  simpa only [sum_const_zero,add_zero] using h

theorem terminal
    (floor : ChildFloor M) (s : Series M.C M.q M.beta G T z D univ k p)
    (L : Ledger M.C M.q M.beta G (T.erase z) k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G M.C) (small : M.C ≤ 23) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (low : ∀ y ∈ liveSet G T, -m ≤ adaptiveScore M.C G T y)
    (fit : Fits (actual G T z D (fun i => graphDegree (side (untrimmed good) i)))
      (supports (counts G T z D (fun i => graphDegree (side (untrimmed good) i))))
      M d w (supportSize G) k m l) :
    let b := actual G T z D (fun i => graphDegree (side (untrimmed good) i))
    let f := supports (counts G T z D (fun i => graphDegree (side (untrimmed good) i)))
    let r := w.base.base.base.base.base.base.base.base.rule M m
    let t := Trial.record G T z D (fun i => graphDegree (side (untrimmed good) i));
    -(d.b.paid:ℤ)*(graphWidth G-p-2*a) - d.b.inactive*(loadOn G univ (univ \ activeSet G)-U) +
        r.bonus M + Layers.targets b w.base.base.fees + Shared.targets b w.base.fees + targets b f w.fees ≤
      2*((M.n-supportSize G:ℕ):ℤ)*l.d0 + 2*((supportSize G-(k+1):ℕ):ℤ)*l.d1 +
      (∑ y ∈ T.erase z ∩ activeSet G, d.cost (cutRow G y)) +
      r.final (t.e z) + (∑ x ∈ univ \ T.erase z, extraO w.base.base.base.base.base.base.base.charges (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Initial.overflows w.base.base.base.base.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Five.overflows w.base.base.base.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Nine.overflows w.base.base.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Layers.overflows w.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Shared.overflows w.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, overflows f w.fees (t.e x)) +
      (d.crossing:ℤ)*t.seven.crossing + (d.b.paid:ℤ)*t.seven.slack2 :=
  terminalOf floor s L h4 cap small good low fit.funded fit.idle fit.pair

#print axioms terminalWith
#print axioms terminalOf
#print axioms select
#print axioms terminal
end
end Erdos151.PriceCheck.Paired.Live.Fork
