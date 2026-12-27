import SevenLinear178
import Inputs179

/-! Reuse the certified host columns. Going from 179 to 178 adds
    exactly four to the active comparison on live rows. The new
    correction depends only on the width and the excess. -/
namespace Erdos151.Cap21.Limit.Seven
open Erdos151.PriceCheck Erdos151.Cap21.Replay
open Erdos151.GeneralLower.PaidDeletion.DirectBand Word
open Erdos151.Cap19 (Slice)

def correctionVec (d : Inputs) : Column true (fun y => correction y.1) :=
  let l := (d.onwidth.sub d.onexcess).sub (V.const _ 1)
  let w := (V.const _ 354800).add (V.mul 3600 l)
  ((V.const _ 434000).maxV w).neg.cast (by
    intro i
    simp only [correction,Nat.cast_ofNat]
    omega)

structure Checked (d : Inputs) (b : Bid) : Prop where
  idle : idleCheck d b 94 330934
  stay : ((V.const _ 266134).sub ((stayVec d b (-20)).add (correctionVec d))).nonneg
  pre : ((d.onheight.sub (V.const _ (-20))).gate
    ((V.const _ 274397).sub (pickVec d b (-20) true))).nonneg
  last : (((V.const _ (-20)).sub d.onheight).gate
    ((V.const _ 427761).sub (pickVec d b (-20) false))).nonneg

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem checked : Checked inputs weights := by
  constructor <;> decide +kernel

theorem live {d : Inputs} {b : Bid} (h : Checked d b)
    (x : CutRow) (valid : ValidRow x) (on : x.live = true) (e B : ℤ) (he : 0 ≤ e)
    (hx : e ≤ x.excess) (lh : x.h ≤ B) (ub : B ≤ x.b) :
    b.surv (-20) x + correction x ≤ 266134 ∧
    (-20 ≤ 3*e+2*B-26 → b.selected (-20) x true e B ≤ 274397) ∧
    (3*e+2*B-26 ≤ -20 → b.selected (-20) x false e B ≤ 427761) := by
  obtain ⟨i,hi,eq⟩ := member (t:=(e,B)) valid on (in_labels he hx lh ub)
  have s := V.of_nonneg _ h.stay hi
  have p := V.of_nonneg _ h.pre hi
  have l := V.of_nonneg _ h.last hi
  simp only [eq,sub_nonneg] at s p l
  have same (j : Slice) : row21 j (-20) x false e B = row21 j (-20) x false 0 0 := by simp [row21]
  simp only [same] at s
  simp only [Bid.surv,Bid.selected,Bid.host,hostBase,on,if_true,mul_zero,add_zero,Bool.false_eq_true,if_false]
  refine ⟨s,fun hit => ?_,fun hit => ?_⟩
  · simpa only [if_pos hit,sub_nonneg,if_true] using p
  · simpa only [if_pos hit,sub_nonneg,Bool.false_eq_true,if_false] using l

#print axioms checked
#print axioms live
end Erdos151.Cap21.Limit.Seven
