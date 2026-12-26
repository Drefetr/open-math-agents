import Rows179

namespace Erdos151.Cap21.Replay
open Erdos151.PriceCheck
open Erdos151.Cap19 (Slice Bounds)
open Erdos151.Cap21 Erdos151.GeneralLower.PaidDeletion.DirectBand Word

structure Inputs where
  offactive : Column false (fun y => let x := y.1; x.activeAt bill21 179)
  offbare : Column false (fun y => let x := y.1; x.bareFlow)
  offbill : Column false (fun y => let x := y.1; bill21 x.d x.b)
  offfloor : Column false (fun y => let x := y.1; -2*(x.b:ℤ))
  offmark : Column false (fun y => let x := y.1; x.markFlow)
  offmiss : Column false (fun y => let x := y.1; let t := 21-x.d; ((3+t)*(2+t)*(1+t)/6-1:ℕ))
  offraw : Column false (fun y => let x := y.1; x.inactiveRaw)
  offtargets : Column false (fun y => let x := y.1; -(x.a:ℤ)-x.q)
  offunused : Column false (fun y => let x := y.1; 2*(x.unused:ℤ))
  offwidth : Column false (fun y => let x := y.1; x.width)
  onactive : Column true (fun y => let x := y.1; x.activeAt bill21 179)
  onbare : Column true (fun y => let x := y.1; x.bareFlow)
  oncross : Column true (fun y => let x := y.1; 2*y.2.2-x.b-x.h)
  onearly : Column true (fun y => let x := y.1; 8+(x.a:ℤ))
  onexcess : Column true (fun y => let x := y.1; x.excess)
  onfee : Column true (fun y => 16+2*y.2.1+4*y.2.2)
  onheight : Column true (fun y => 3*y.2.1+2*y.2.2-26)
  onhit : Column true (fun y => let x := y.1; x.hitAt bill21 21 0)
  oninactive : Column true (fun y => let x := y.1; x.inactiveAt bill21 0)
  onloss : Column true (fun y => 2*y.2.1)
  onmark : Column true (fun y => let x := y.1; x.markFlow)
  ontax : Column true (fun y => let x := y.1; 2*(x.h:ℤ)+x.r)
  ontwice : Column true (fun y => let x := y.1; 2*(x.h:ℤ))
  onwidth : Column true (fun y => let x := y.1; x.width)
  c : (r : ℤ) → Column true (lateC r)
  t : (r : ℤ) → Column true (lateT r)

set_option maxHeartbeats 2000000

def idleValue (b : Bid) (s : ℕ) (y : Row) : ℤ :=
  let x := y.1
  let cost := bill21 x.d x.b
  let t := (s:ℤ)+(-(x.a:ℤ)-x.q)
  let h := 21-x.d
  let missed := (3+h)*(2+h)*(1+h)/6-1
  b.u*x.bareFlow + b.v*x.markFlow + (b.paid:ℤ)*x.width +
    b.inactive*x.width + (b.f:ℤ)*x.activeAt bill21 179 +
    (b.g:ℤ)*((x.inactiveRaw:ℤ)-2*x.unused+x.markFlow-max (4*t-cost) (-2*(x.b:ℤ))) +
    (b.h:ℤ)*((x.inactiveRaw:ℤ)+x.markFlow-max (4*t-cost) (2*max 0 (t-missed)))

def idleVec (d : Inputs) (b : Bid) (s : ℕ) : Column false (idleValue b s) :=
  let t := (V.const _ s).add d.offtargets
  let a := (V.mul 4 t).sub d.offbill
  let g := ((d.offraw.sub d.offunused).add d.offmark).sub (a.maxV d.offfloor)
  let h := (d.offraw.add d.offmark).sub
    (a.maxV (V.mul 2 ((V.const _ 0).maxV (t.sub d.offmiss))))
  let v := (V.scale b.u d.offbare).add (V.scale b.v d.offmark)
  let v := (v.add (V.mul b.paid d.offwidth)).add (V.scale b.inactive d.offwidth)
  ((v.add (V.mul b.f d.offactive)).add (V.mul b.g g)).add (V.mul b.h h)

def hostVec (d : Inputs) (b : Bid) : Column true (fun y =>
    b.u*y.1.bareFlow + b.v*y.1.markFlow + (b.paid:ℤ)*y.1.width +
    (b.f:ℤ)*y.1.activeAt bill21 179 + (b.g:ℤ)*y.1.inactiveAt bill21 0 +
    (b.h:ℤ)*y.1.hitAt bill21 21 0 + ((b.root:ℤ)+b.energy)*y.1.excess) :=
  let v := (V.scale b.u d.onbare).add (V.scale b.v d.onmark)
  let v := (v.add (V.mul b.paid d.onwidth)).add (V.mul b.f d.onactive)
  ((v.add (V.mul b.g d.oninactive)).add (V.mul b.h d.onhit)).add
    (V.scale ((b.root:ℤ)+b.energy) d.onexcess)

def valueVec {n : ℕ} {c t e : ℕ → ℤ} (j : Slice) (m : ℤ)
    (a : V n c) (b : V n t) (l : V n e) : V n (fun i => j.value m (c i) (t i) (e i)) :=
  if h : m < j.r then
    ((((V.mul j.c a).add (V.mul j.t b)).add (V.mul j.cs (a.sub l))).add
      (V.mul j.ts (b.sub l))).cast (by intro i; simp only [Erdos151.Cap19.Slice.value,if_pos h])
  else (V.const n 0).cast (by intro i; simp only [Erdos151.Cap19.Slice.value,if_neg h])

def sliceVec (d : Inputs) (m : ℤ) (pre : Bool) (j : Slice) :
    Column true (fun y => row21 j m y.1 pre y.2.1 y.2.2) :=
  let loss : Column true (fun y => if pre then 2*y.2.1 else 0) :=
    if h : pre then d.onloss.cast (by intro i; simp only [if_pos h])
    else (V.const _ 0).cast (by intro i; simp only [if_neg h])
  let late := valueVec j m (d.c j.r) (d.t j.r) loss
  if h : pre then
    let early := valueVec j m (V.const _ 8) d.onearly (V.const _ 0)
    let cond := d.onheight.sub (V.const _ j.r)
    (late.add (cond.gate (early.sub late))).cast (by
      intro i
      simp only [row21,h,Bool.true_and,decide_eq_true_eq,sub_nonneg,lateC,lateT]
      split <;> omega)
  else late.cast (by intro i; simp [row21,h,lateC,lateT])

def cutsVec (d : Inputs) (m : ℤ) (pre : Bool) (js : List Slice) :
    Column true (fun y => (js.map fun j => row21 j m y.1 pre y.2.1 y.2.2).sum) :=
  match js with
  | [] => (V.const _ 0).cast (by simp)
  | j :: rest => ((sliceVec d m pre j).add (cutsVec d m pre rest)).cast
      (by intro i; simp only [List.map_cons,List.sum_cons])

def stayVec (d : Inputs) (b : Bid) (m : ℤ) :=
  let bonus := ((V.const _ (m+26)).sub d.ontwice).gate (V.const _ b.reserve)
  ((hostVec d b).add bonus).add (cutsVec d m false b.cuts)

def pickVec (d : Inputs) (b : Bid) (m : ℤ) (pre : Bool) :=
  let v := ((hostVec d b).sub (V.scale b.inactive d.ontax)).sub (V.mul b.paid d.onfee)
  let loss : Column true (fun y => if pre then (b.energy:ℤ)*(2*y.2.1) else 0) :=
    if h : pre then (V.mul b.energy d.onloss).cast (by intro i; simp only [if_pos h])
    else (V.const _ 0).cast (by intro i; simp only [if_neg h])
  ((v.sub loss).add (cutsVec d m pre b.cuts)).add (V.mul b.crossing d.oncross)

def idleCheck (d : Inputs) (b : Bid) (s : ℕ) (v : ℤ) :=
  ((V.const _ v).sub (idleVec d b s)).nonneg

def liveCheck (d : Inputs) (b : Bid) (m : ℤ) (v : Live) :=
  ((V.const _ v.stay).sub (stayVec d b m)).nonneg &&
  ((d.onheight.sub (V.const _ m)).gate
    ((V.const _ v.pre).sub (pickVec d b m true))).nonneg &&
  (((V.const _ m).sub d.onheight).gate
    ((V.const _ v.last).sub (pickVec d b m false))).nonneg

theorem idle_ok {d : Inputs} {b : Bid} {s : ℕ} {v : ℤ}
    (h : idleCheck d b s v) (x : CutRow) (valid : ValidRow x) (off : x.live = false) :
    b.off s x ≤ v := by
  obtain ⟨i,hi,eq⟩ := member (t:=(0,0)) valid off (by simp)
  have e := V.of_nonneg _ h hi
  change 0 ≤ v - idleValue b s (lane false i) at e
  rw [eq] at e
  have same : b.off s x = idleValue b s (x,0,0) := by
    simp [Bid.off,Bid.host,hostBase,idleValue, CutRow.excess,CutRow.inactiveAt,CutRow.inactiveCharge,
      CutRow.hitAt,CutRow.hitCharge,CutRow.markFlow,off,sub_eq_add_neg,add_assoc]
    ring
  exact same.le.trans (sub_nonneg.mp e)

theorem live_ok {d : Inputs} {b : Bid} {m : ℤ} {v : Live} (h : liveCheck d b m v)
    (x : CutRow) (valid : ValidRow x) (on : x.live = true) (e B : ℤ) (he : 0 ≤ e)
    (hx : e ≤ x.excess) (lh : x.h ≤ B) (ub : B ≤ x.b) :
    b.surv m x ≤ v.stay ∧ (m ≤ 3*e+2*B-26 → b.selected m x true e B ≤ v.pre) ∧
    (3*e+2*B-26 ≤ m → b.selected m x false e B ≤ v.last) := by
  obtain ⟨i,hi,eq⟩ := member (t:=(e,B)) valid on (in_labels he hx lh ub)
  obtain ⟨⟨hs,hp⟩,hl⟩ := (show _ ∧ _ from Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp)
  have s := V.of_nonneg _ hs hi
  have p := V.of_nonneg _ hp hi
  have l := V.of_nonneg _ hl hi
  simp only [eq,sub_nonneg] at s p l
  have same (j : Slice) : row21 j m x false e B = row21 j m x false 0 0 := by simp [row21]
  simp only [same] at s
  simp only [Bid.surv,Bid.selected,Bid.host,hostBase,on,if_true,mul_zero,add_zero,Bool.false_eq_true,if_false]
  refine ⟨s,fun hit => ?_,fun hit => ?_⟩
  · simpa only [if_pos hit,sub_nonneg,if_true] using p
  · simpa only [if_pos hit,sub_nonneg,Bool.false_eq_true,if_false] using l

#print axioms idle_ok
#print axioms live_ok
end Erdos151.Cap21.Replay
