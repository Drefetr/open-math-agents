import NestedTest
import TrioFit173
import NestedColstart0
import NestedColnow0
import NestedColstart1
import NestedColnow1
import NestedColstart2
import NestedColnow2
namespace Erdos151.Cap21.Nested.Trio
open Erdos151.PriceCheck Erdos151.Cap21.Replay
open Erdos151.GeneralLower.PaidDeletion.DirectBand Word
open Erdos151.Cap19 (Slice Bounds)
open Erdos151.Cap21.Paired (Line feeVec validLine)
set_option maxHeartbeats 3000000

open Reach (off Direction width cost gap price adjust lineBound drop links minVec)

open Triple (slice stay selected)
open Reach (Direction)

def bareAt (first : Bool) (y : Replay.Row) : ℤ := if first then y.1.b else y.2.2
def raw (f : Bool) (r : ℤ) (y : Replay.Row) := (r-1-bareAt f y)/3
def data (f : Bool) (r : ℤ) : Column true (raw f r) :=
  if h : r = 0 then
    if hf : f then Packed.start0.cast (by intro i; rw [h,hf]; rfl)
    else Packed.now0.cast (by intro i; simp [raw,bareAt,h,hf])
  else if h : r = 1 then
    if hf : f then Packed.start1.cast (by intro i; rw [h,hf]; rfl)
    else Packed.now1.cast (by intro i; simp [raw,bareAt,h,hf])
  else if h : r = 2 then
    if hf : f then Packed.start2.cast (by intro i; rw [h,hf]; rfl)
    else Packed.now2.cast (by intro i; simp [raw,bareAt,h,hf])
  else ⟨0,0,false,by simp⟩

def capVec (d : Inputs) (f : Bool) (r : ℤ) :
    Column true (fun y => max 0 (min y.1.excess (raw f r y))) :=
  let a := (data f (r%3)).add (V.const _ (r/3))
  ((V.const _ 0).maxV (d.onexcess.neg.maxV a.neg).neg).cast
    (by intro i; simp only [raw]; omega)

def height := (V.mul 3 Reach.Packed.ex).add Priority.Packed.bare

def sliceVec (d : Inputs) (m : ℤ) (pre bad : Bool) (j : Slice) :
    Column true (fun y => slice j m y.1 pre bad y.2.1 y.2.2) :=
  let loss : Column true (fun y => if pre then drop bad y.2.1 else 0) :=
    if h : pre then
      if hb : bad then (Capped.lossVec d).cast (by intro i; simp [h,hb,drop])
      else ((Capped.lossVec d).add Reach.Packed.ex).cast (by intro i; simp [h,hb,drop])
    else (V.const _ 0).cast (by intro i; simp [h])
  let late := valueVec j m (capVec d false j.r) (capVec d true j.r) loss
  if h : pre then
    let early := valueVec j m (V.const _ 8) d.onearly (V.const _ 0)
    let cond := height.sub (V.const _ j.r)
    (late.add (cond.gate (early.sub late))).cast (by
      intro i
      simp only [slice,h,Bool.true_and,decide_eq_true_eq,sub_nonneg,raw,bareAt,Bool.false_eq_true,if_false,if_true]
      split <;> omega)
  else late.cast (by intro i; simp [slice,h,raw,bareAt,Bool.false_eq_true])

def cutsVec (d : Inputs) (m : ℤ) (pre bad : Bool) (js : List Slice) :
    Column true (fun y => (js.map fun j => slice j m y.1 pre bad y.2.1 y.2.2).sum) :=
  match js with
  | [] => (V.const _ 0).cast (by simp)
  | j :: rest => ((sliceVec d m pre bad j).add (cutsVec d m pre bad rest)).cast
      (by intro i; simp only [List.map_cons,List.sum_cons])

def stayVec (d : Inputs) (a : Direction) (m : ℤ) :=
  let t := (hostVec d a.b).add (V.mul a.rate Reach.Packed.active)
  let bonus := (V.const _ a.b.reserve).add (V.mul a.rate Reach.Packed.paths)
  let gate := ((V.const _ m).sub Priority.Packed.bare).gate bonus
  ((t.sub (V.scale a.cross Reach.Packed.loss)).add gate).add (cutsVec d m false false a.b.cuts)

def pickVec (d : Inputs) (a : Direction) (m : ℤ) (pre bad : Bool) :=
  let b := a.b
  let t := (hostVec d b).add (V.mul a.rate Reach.Packed.active)
  let v := (t.sub (V.scale b.inactive d.ontax)).sub (V.mul b.paid d.onfee)
  let loss : Column true (fun y => if pre then (b.energy:ℤ)*(2*y.2.1) else 0) :=
    if h : pre then (V.mul b.energy d.onloss).cast (by intro i; simp only [if_pos h])
    else (V.const _ 0).cast (by intro i; simp only [if_neg h])
  let ext : Column true (fun y => if pre then (if bad then -(a.counter:ℤ) else 0)
                                   else (a.rate:ℤ)*links y.1) :=
    if h : pre then (V.const _ (if bad then -(a.counter:ℤ) else 0)).cast (by intro i; simp [h])
    else (V.mul a.rate Reach.Packed.paths).cast (by intro i; simp [h])
  ((((v.sub loss).add (cutsVec d m pre bad b.cuts)).add (V.scale a.cross d.oncross)).add ext).sub
    (feeVec d a.toDirection)

def liveTest (p : Permit) (d : Inputs) (a : Offer) (m : ℤ) (v : Live) :=
  let gain := onBonus d a
  let pre := height.sub (V.const _ m)
  let final := (V.const _ m).sub height
  pass d p a.window ((V.const _ v.stay).sub (((stayVec d a.dir m).add gain).add (minVec d a.dir.head a.dir.more))) &&
  pass d p a.window (pre.gate ((V.const _ v.pre).sub ((pickVec d a.dir m true true).add gain))) &&
  pass d p a.window (pre.gate ((V.const _ v.pre).sub ((pickVec d a.dir m true false).add gain))) &&
  pass d p a.window (pre.gate (final.gate ((V.const _ v.last).sub ((pickVec d a.dir m false false).add gain |>.add (lastBonus a)))))

theorem liveTest_ok {p : Permit} {d : Inputs} {a : Offer} {m : ℤ} {v : Live} (h : liveTest p d a m v)
    (x : CutRow) (valid : ValidRow x) (on : x.live = true) (ok : a.window.allows x) (e B : ℤ) (he : 0 ≤ e)
    (hx : e ≤ x.excess) (lh : x.h ≤ B) (ub : B ≤ x.b) :
    stay a.dir m x B + bonus a x + Reach.cost a.dir x B ≤ v.stay ∧
    (m ≤ 3*e+B → ∀ bad, selected a.dir m x true bad e B + bonus a x - a.dir.toDirection.fee x ≤ v.pre) ∧
    (3*e+B = m → selected a.dir m x false false e B + bonus a x + endGain a x - a.dir.toDirection.fee x ≤ v.last) := by
  obtain ⟨i,hi,eq⟩ := member (t:=(e,B)) valid on (in_labels he hx lh ub)
  simp only [liveTest,Bool.and_eq_true] at h
  have s := pass_ok h.1.1.1 hi eq on ok
  have p := pass_ok h.1.1.2 hi eq on ok
  have q := pass_ok h.1.2 hi eq on ok
  have l := pass_ok h.2 hi eq on ok
  have same (j : Slice) : slice j m x false false e B = slice j m x false false 0 B := by simp [slice]
  simp only [eq,sub_nonneg,same,portion_eq on] at s p q l
  push_cast at p q l
  simp only [stay,selected,bonus,flag21,Bid.host,hostBase,on,if_true,mul_zero,add_zero,Bool.false_eq_true,if_false,Bool.true_eq_false,false_and,sub_zero]
  refine ⟨s,fun hit bad => ?_,fun hit => ?_⟩
  · rw [add_sub_right_comm]
    cases bad
    · simpa only [if_pos hit,sub_nonneg,if_true,Bool.false_eq_true,if_false] using q
    · simpa only [if_pos hit,sub_nonneg,if_true] using p
  · rw [add_sub_right_comm]
    rw [add_sub_right_comm]
    simpa only [hit,le_refl,same,sub_zero,sub_nonneg,if_true,Bool.false_eq_true,if_false] using l

#print axioms liveTest_ok
end Erdos151.Cap21.Nested.Trio
