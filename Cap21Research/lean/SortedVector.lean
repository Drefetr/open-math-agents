import SortedTags
/-! Signed prices on the number of preliminary states above a threshold.
    The reduction in the ordinary preliminary bound is charged on all rows. -/
namespace Erdos151.Cap21.Limit.Sorted
open MaxScreen MaxScreen.Plan
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Cap21.Replay Word
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Erdos151.Adaptive.Trial (initial)

set_option maxHeartbeats 4000000


structure Charge where
  w0 : ℤ
  w1 : ℤ
  w2 : ℤ
  w3 : ℤ
  w4 : ℤ
  w5 : ℤ
  w6 : ℤ
  w7 : ℤ
  w8 : ℤ
  w9 : ℤ
  w10 : ℤ
  w11 : ℤ
  second : ℕ

def Charge.cut (s : Charge) (a : ℤ) : ℤ :=
  (if (s.second:ℤ)+4 ≤ a then 1 else 0) + (if (s.second:ℤ)+7 ≤ a then 1 else 0) +
    (if (s.second:ℤ)+10 ≤ a then 1 else 0) + (if (s.second:ℤ)+13 ≤ a then 1 else 0)

def Charge.tax (s : Charge) (r : Terms) (x : CutRow) : ℤ :=
  2*(r.reserve:ℤ)*s.cut (initial x - 26)

def checkDel (p : Plan) (r : Terms) (s : Charge) (d : Inputs) (pre : Bool) :=
  let cap := (V.const _ p.ceiling).sub (startVec d)
  let lift := steps d.onloss (fun e => (r.rule p).deletion pre e) 13
  let fee := V.scale (2*(p.b.paid:ℤ)) (d.ontax.sub d.ontwice)
  let loss := fun (t : ℤ) => ((startVec d).sub (V.const _ ((s.second:ℤ)+t))).gate (V.const _ 1)
  let tax := V.scale (2*(r.reserve:ℤ)) ((((loss 4).add (loss 7)).add (loss 10)).add (loss 13))
  let price := ((((pickVec d p.extended (-20) pre).sub fee).add (V.const _ (8*(p.b.f:ℤ)))).add lift).sub tax
  if pre then
    let credit := (d.onheight.sub (V.const _ p.low)).gate
      ((d.onheight.sub (startVec d)).gate (V.const _ p.credit))
    let gate := fun t k => (d.onheight.sub (V.const _ t)).gate (V.const _ k)
    let stamp := ((((((((((((gate (-1) s.w0).add (gate 0 s.w1)).add (gate 1 s.w2)).add (gate 2 s.w3)).add (gate 3 s.w4)).add (gate 4 s.w5)).add (gate 5 s.w6)).add (gate 6 s.w7)).add (gate 7 s.w8)).add (gate 8 s.w9)).add (gate 9 s.w10)).add (gate 10 s.w11))
    (cap.gate ((d.onheight.sub (V.const _ (-20))).gate
      ((V.const _ p.l.pre).sub ((price.add credit).add stamp)))).nonneg
  else
    (cap.gate (((V.const _ (-20)).sub d.onheight).gate
      ((V.const _ p.l.last).sub price))).nonneg

def checked (p : Plan) (r : Terms) (s : Charge) :=
  checkDel p r s inputs true && checkDel p r s inputs false

theorem deletion {p : Plan} {r : Terms} {s : Charge} (ok : checked p r s)
    {x : CutRow} (v : P.valid x) (on : x.live = true) (cap : p.active x)
    {e B : ℤ} (he : 0 ≤ e) (hx : e ≤ x.excess) (lh : x.h ≤ B) (ub : B ≤ x.b) :
    (-20 ≤ P.height e B → pick P p.seed (-20) x true e B +
       (r.rule p).deletion true e - s.tax r x +
       (if p.low ≤ P.height e B ∧ e = x.excess ∧ B = x.b then (p.credit:ℤ) else 0) +
       ((((((((((((if (-1) ≤ P.height e B then s.w0 else 0) +
         (if 0 ≤ P.height e B then s.w1 else 0)) +
         (if 1 ≤ P.height e B then s.w2 else 0)) +
         (if 2 ≤ P.height e B then s.w3 else 0)) +
         (if 3 ≤ P.height e B then s.w4 else 0)) +
         (if 4 ≤ P.height e B then s.w5 else 0)) +
         (if 5 ≤ P.height e B then s.w6 else 0)) +
         (if 6 ≤ P.height e B then s.w7 else 0)) +
         (if 7 ≤ P.height e B then s.w8 else 0)) +
         (if 8 ≤ P.height e B then s.w9 else 0)) +
         (if 9 ≤ P.height e B then s.w10 else 0)) +
         (if 10 ≤ P.height e B then s.w11 else 0)) ≤ p.l.pre) ∧
    (P.height e B ≤ -20 → pick P p.seed (-20) x false e B +
        (r.rule p).deletion false e - s.tax r x ≤ p.l.last) := by
  obtain ⟨i,hi,eq⟩ := member (t:=(e,B)) (show ValidRow x from v) on (in_labels he hx lh ub)
  simp only [checked,Bool.and_eq_true,checkDel,if_true,Bool.false_eq_true,if_false] at ok
  have pre := V.of_nonneg _ ok.1 hi
  have last := V.of_nonneg _ ok.2 hi
  have ab := v.2.2.1
  have md : x.m+x.b ≤ 21 := v.2.1
  have qm := v.2.2.2.1
  have st : ((3:ℕ):ℤ)*x.excess+2*x.h+((2:ℕ):ℤ)*(8+x.a)-42 = initial x-26 := by
    unfold initial CutRow.h
    omega
  have ex : (min 13 ((2*e).toNat/2) : ℕ) = e.toNat := by
    unfold CutRow.excess at hx
    rw [if_pos on] at hx
    omega
  have cap' : initial x - 26 ≤ p.ceiling := of_decide_eq_true cap
  have shift : p.extended.host 0 x + 8*(p.b.f:ℤ) = P.host p.b 0 x := by
    simp only [P,atOrder,extended,Bid.host,hostBase,CutRow.activeAt,CutRow.activeCharge,on,if_true]
    push_cast
    ring
  have same (pre : Bool) : p.extended.selected (-20) x pre e B - p.seed.fee x + 8*(p.b.f:ℤ) =
      pick P p.seed (-20) x pre e B := by
    unfold Bid.selected pick Model.pick
    rw [← show p.extended.host 0 x + 8*(p.b.f:ℤ) = P.host p.seed.b 0 x from shift]
    change _ = p.extended.host 0 x + 8*(p.b.f:ℤ) - p.extended.inactive*(2*(x.h:ℤ)+x.r) -
      (p.extended.paid:ℤ)*(16+2*e+4*B) - (if pre then (p.extended.energy:ℤ)*(2*e) else 0) +
      (p.extended.cuts.map fun j => row21 j (-20) x pre e B).sum +
      (p.extended.crossing:ℤ)*(2*B-x.b-x.h) - p.seed.fee x
    ring
  simp only [eq,add_sub_cancel_left,st,sub_nonneg,if_pos cap',ex,Int.toNat_of_nonneg he] at pre last
  have first : initial x-26 ≤ 3*e+2*B-26 ↔ e = x.excess ∧ B = x.b := by
    unfold initial
    omega
  rw [← same,← same]
  simp only [Offer.fee,seed,Bid.selected,Bid.host,hostBase,on,if_true,mul_zero,add_zero,Bool.false_eq_true,if_false]
  constructor
  · intro test
    have ht : -20 ≤ 3*e+2*B-26 := test
    simpa only [Charge.tax,Charge.cut,if_pos ht,sub_nonneg,first,← ite_and,show P.height e B = 3*e+2*B-26 from rfl,
      if_true] using pre
  · intro test
    simpa only [Charge.tax,Charge.cut,if_pos (show 3*e+2*B-26 ≤ -20 from test),sub_nonneg,Bool.false_eq_true,if_false] using last

#print axioms deletion
end Erdos151.Cap21.Limit.Sorted
