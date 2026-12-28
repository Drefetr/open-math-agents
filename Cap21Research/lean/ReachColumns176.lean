import ReachColinactive
import ReachColactive
import ReachColpaths
import ReachColloss
import ReachColex
import ReachColstep0
import ReachColstep1
import ReachColstep2
import ReachFit176
import CappedColumns177

/-! Pointwise checks on every legitimate pair of current labels.
The upper bound on a preterminal row must hold for both values of
the large-loss indicator. -/
namespace Erdos151.Cap21.Reach
open Erdos151.PriceCheck Erdos151.Cap21.Replay
open Erdos151.GeneralLower.PaidDeletion.DirectBand Word
open Erdos151.Cap19 (Slice Bounds)
open Erdos151.Cap21.Paired (Line feeVec validLine)
set_option maxHeartbeats 3000000

def raw (r : ℤ) (y : Row) := (r-1+2*(13-y.2.2))/3
def data (r : ℤ) : Column true (raw r) :=
  if h : r = 0 then Packed.step0.cast (by intro i; rw [h]; rfl) else
  if h : r = 1 then Packed.step1.cast (by intro i; rw [h]; rfl) else
  if h : r = 2 then Packed.step2.cast (by intro i; rw [h]; rfl) else
  ⟨0,0,false,by simp⟩

def remVec (d : Inputs) (r : ℤ) :
    Column true (fun y => max 0 (min y.1.excess (raw r y))) :=
  let a := (data (r%3)).add (V.const _ (r/3))
  ((V.const _ 0).maxV (d.onexcess.neg.maxV a.neg).neg).cast
    (by intro i; simp only [raw]; omega)

def priceVec (d : Inputs) (l : Line) :
    Column true (fun y => price l y.1 y.2.2) :=
  let w := d.onwidth.sub (V.mul 2 Packed.loss)
  let t : Column true (fun y => if l.slope < 0 then width y.1 y.2.2-y.1.excess-1
      else width y.1 y.2.2) :=
    if h : l.slope < 0 then
      ((w.sub d.onexcess).sub (V.const _ 1)).cast (by intro i; simp [h,width])
    else w.cast (by intro i; simp [h,width])
  (V.const _ (2*l.intercept)).add (V.scale l.slope t)

def minVec (d : Inputs) (h : Line) (ls : List Line) :
    Column true (fun y => adjust h ls y.1 y.2.2) :=
  match ls with
  | [] => (priceVec d h).cast (by intro i; simp [adjust])
  | l::rest =>
    ((priceVec d l).neg.maxV (minVec d h rest).neg).neg.cast (by
      intro i; simp only [adjust]; omega)

def sliceVec (d : Inputs) (m : ℤ) (pre bad : Bool) (j : Slice) :
    Column true (fun y => slice j m y.1 pre bad y.2.1 y.2.2) :=
  let loss : Column true (fun y => if pre then drop bad y.2.1 else 0) :=
    if h : pre then
      if hb : bad then (Capped.lossVec d).cast (by intro i; simp [h,hb,drop])
      else ((Capped.lossVec d).add Packed.ex).cast (by intro i; simp [h,hb,drop])
    else (V.const _ 0).cast (by intro i; simp [h])
  let late := valueVec j m (remVec d j.r) (d.t j.r) loss
  if h : pre then
    let early := valueVec j m (V.const _ 8) d.onearly (V.const _ 0)
    let cond := d.onheight.sub (V.const _ j.r)
    (late.add (cond.gate (early.sub late))).cast (by
      intro i
      simp only [slice,h,Bool.true_and,decide_eq_true_eq,sub_nonneg,raw,lateT]
      split <;> omega)
  else late.cast (by intro i; simp [slice,h,raw,lateT])

def cutsVec (d : Inputs) (m : ℤ) (pre bad : Bool) (js : List Slice) :
    Column true (fun y => (js.map fun j => slice j m y.1 pre bad y.2.1 y.2.2).sum) :=
  match js with
  | [] => (V.const _ 0).cast (by simp)
  | j :: rest => ((sliceVec d m pre bad j).add (cutsVec d m pre bad rest)).cast
      (by intro i; simp only [List.map_cons,List.sum_cons])

def stayVec (d : Inputs) (a : Direction) (m : ℤ) :=
  let t := (hostVec d a.b).add (V.mul a.rate Packed.active)
  let bonus := (V.const _ a.b.reserve).add (V.mul a.rate Packed.paths)
  let gate := ((V.const _ (m+26)).sub
    ((d.ontwice.add (V.mul 2 (d.onearly.sub (V.const _ 8)))).sub (V.mul 2 Packed.loss))).gate bonus
  ((t.sub (V.scale a.cross Packed.loss)).add gate).add (cutsVec d m false false a.b.cuts)

def pickVec (d : Inputs) (a : Direction) (m : ℤ) (pre bad : Bool) :=
  let b := a.b
  let t := (hostVec d b).add (V.mul a.rate Packed.active)
  let v := (t.sub (V.scale b.inactive d.ontax)).sub (V.mul b.paid d.onfee)
  let loss : Column true (fun y => if pre then (b.energy:ℤ)*(2*y.2.1) else 0) :=
    if h : pre then (V.mul b.energy d.onloss).cast (by intro i; simp only [if_pos h])
    else (V.const _ 0).cast (by intro i; simp only [if_neg h])
  let ext : Column true (fun y => if pre then (if bad then -(a.counter:ℤ) else 0)
                                   else (a.rate:ℤ)*links y.1) :=
    if h : pre then (V.const _ (if bad then -(a.counter:ℤ) else 0)).cast (by intro i; simp [h])
    else (V.mul a.rate Packed.paths).cast (by intro i; simp [h])
  ((((v.sub loss).add (cutsVec d m pre bad b.cuts)).add (V.scale a.cross d.oncross)).add ext).sub
    (feeVec d a.toDirection)

def offTest (d : Inputs) (a : Direction) (s : ℕ) (v : ℤ) :=
  ((V.const _ v).sub ((idleVec d a.b s).add (V.mul a.rate Packed.inactive))).nonneg

theorem off_ok {d : Inputs} {a : Direction} {s : ℕ} {v : ℤ}
    (h : offTest d a s v) (x : CutRow) (valid : ValidRow x) (no : x.live = false) :
    off a s x ≤ v := by
  obtain ⟨i,hi,eq⟩ := member (t:=(0,0)) valid no (by simp)
  have e := V.of_nonneg _ h hi
  have same : a.b.off s x = idleValue a.b s (x,0,0) := by
    simp [Bid.off,Bid.host,hostBase,idleValue, CutRow.excess,CutRow.inactiveAt,CutRow.inactiveCharge,
      CutRow.hitAt,CutRow.hitCharge,CutRow.markFlow,no,sub_eq_add_neg,add_assoc]
    ring
  unfold off
  rw [same]
  exact sub_nonneg.mp (by simpa only [eq] using e)

def liveTest (d : Inputs) (a : Direction) (m : ℤ) (v : Live) :=
  ((V.const _ v.stay).sub ((stayVec d a m).add (minVec d a.head a.more))).nonneg &&
  ((d.onheight.sub (V.const _ m)).gate ((V.const _ v.pre).sub (pickVec d a m true true))).nonneg &&
  ((d.onheight.sub (V.const _ m)).gate ((V.const _ v.pre).sub (pickVec d a m true false))).nonneg &&
  (((V.const _ m).sub d.onheight).gate ((V.const _ v.last).sub (pickVec d a m false false))).nonneg

theorem liveTest_ok {d : Inputs} {a : Direction} {m : ℤ} {v : Live} (h : liveTest d a m v)
    (x : CutRow) (valid : ValidRow x) (on : x.live = true) (e B : ℤ) (he : 0 ≤ e)
    (hx : e ≤ x.excess) (lh : x.h ≤ B) (ub : B ≤ x.b) :
    stay a m x B + cost a x B ≤ v.stay ∧
    (m ≤ 3*e+2*B-26 → ∀ bad, selected a m x true bad e B - a.toDirection.fee x ≤ v.pre) ∧
    (3*e+2*B-26 ≤ m → selected a m x false false e B - a.toDirection.fee x ≤ v.last) := by
  obtain ⟨i,hi,eq⟩ := member (t:=(e,B)) valid on (in_labels he hx lh ub)
  simp only [liveTest,Bool.and_eq_true] at h
  have s := V.of_nonneg _ h.1.1.1 hi
  have p := V.of_nonneg _ h.1.1.2 hi
  have q := V.of_nonneg _ h.1.2 hi
  have l := V.of_nonneg _ h.2 hi
  have same (j : Slice) : slice j m x false false e B = slice j m x false false 0 B := by simp [slice]
  simp only [eq,sub_nonneg,same] at s p q l
  have gg : 2*(x.h:ℤ)+2*(8+(x.a:ℤ)-8)-2*((x.b:ℤ)-B) ≤ m+26 ↔ 2*B ≤ m+26 := by
    have := valid.2.2.1
    unfold CutRow.h
    omega
  push_cast at s
  simp only [gg] at s
  simp only [stay,selected,Bid.host,hostBase,on,if_true,mul_zero,add_zero,Bool.false_eq_true,if_false]
  refine ⟨s,fun hit bad => ?_,fun hit => ?_⟩
  · cases bad
    · simpa only [if_pos hit,sub_nonneg,if_true,Bool.false_eq_true,if_false] using q
    · simpa only [if_pos hit,sub_nonneg,if_true] using p
  · simpa only [if_pos hit,same,sub_nonneg,if_true,Bool.false_eq_true,if_false] using l

def degreeTest (a : Direction) (k : ℕ) (idle shift : ℤ) : Bool :=
  ((List.range 22).all fun i => decide (a.b.line (k+3) false i ≤ idle)) &&
  (a.head :: a.more).all fun l => decide (-(a.penalty:ℤ) ≤ l.slope) &&
    (List.range 22).all fun i => decide (a.b.line (k+3) true i ≤ shift + l.intercept + l.slope*i)

theorem degreeTest_ok {a : Direction} {k : ℕ} {idle shift : ℤ} (h : degreeTest a k idle shift) :
    (∀ i, i ≤ 21 → a.b.line (k+3) false i ≤ idle) ∧
    ∀ x : CutRow, x.live = true → ∀ B : ℤ, ∀ i j : ℕ, i ≤ 21 → j ≤ 21 → (i:ℤ)+j ≤ width x B →
      a.b.line (k+3) true i + a.b.line (k+3) true j ≤
        2*shift + cost a x B + (a.penalty:ℤ)*gap x B ((i:ℤ)+j) := by
  simp only [degreeTest,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] at h
  refine ⟨fun i hi => h.1 i (by omega),?_⟩
  intro x on B i j di dj w
  have each (l : Line) (hl : l ∈ a.head :: a.more) : validLine a.b a.penalty (k+2) shift l :=
    ⟨(h.2 l hl).1,fun i hi => (h.2 l hl).2 i (by omega)⟩
  have pick (ls : List Line) : ∃ l ∈ a.head :: ls, adjust a.head ls x B = price l x B := by
    induction ls with
    | nil => exact ⟨_,List.mem_cons_self ..,rfl⟩
    | cons l ls ih =>
      rw [adjust]
      rcases le_total (price l x B) (adjust a.head ls x B) with ht|ht
      · exact ⟨l,by simp,min_eq_left ht⟩
      obtain ⟨r,hr,eq⟩ := ih
      exact ⟨r,by simp at hr ⊢; tauto,(min_eq_right ht).trans eq⟩
  obtain ⟨l,hl,eq⟩ := pick a.more
  rw [cost,eq]
  exact lineBound (each l hl) on di dj w

#print axioms liveTest_ok
#print axioms degreeTest_ok
end Erdos151.Cap21.Reach
