import CappedFit177
import PairColumns178
import MaxVectors

/-! The input columns are the certified ones from 179. In particular,
    onloss contains twice the deletion excess, including all interior
    bare labels. The capped lookup is performed on that same column. -/
namespace Erdos151.Cap21.Capped
open Erdos151.PriceCheck Erdos151.Cap21.Replay
open Erdos151.GeneralLower.PaidDeletion.DirectBand Word
open Erdos151.Cap19 (Slice Bounds)
open Erdos151.Cap21.Paired (Line Direction adjust feeVec adjustVec validLine lineBound)
set_option maxHeartbeats 2000000

def lossVec (d : Inputs) : Column true (fun y => clipped y.2.1) :=
  (Limit.MaxScreen.steps d.onloss Int.ofNat 8).cast (by
    intro i
    unfold clipped
    change ((min 8 ((2*(lane true i).2.1).toNat/2) : ℕ) : ℤ) = ((min 8 (lane true i).2.1.toNat : ℕ) : ℤ)
    omega)

def sliceVec (d : Inputs) (m : ℤ) (pre : Bool) (j : Slice) :
    Column true (fun y => cappedRow j m y.1 pre y.2.1 y.2.2) :=
  let loss : Column true (fun y => if pre then clipped y.2.1 else 0) :=
    if h : pre then (lossVec d).cast (by intro i; simp only [if_pos h])
    else (V.const _ 0).cast (by intro i; simp only [if_neg h])
  let late := valueVec j m (d.c j.r) (d.t j.r) loss
  if h : pre then
    let early := valueVec j m (V.const _ 8) d.onearly (V.const _ 0)
    let cond := d.onheight.sub (V.const _ j.r)
    (late.add (cond.gate (early.sub late))).cast (by
      intro i
      simp only [cappedRow,h,Bool.true_and,decide_eq_true_eq,sub_nonneg,lateC,lateT]
      split <;> omega)
  else late.cast (by intro i; simp [cappedRow,h,lateC,lateT])

def cutsVec (d : Inputs) (m : ℤ) (pre : Bool) (js : List Slice) :
    Column true (fun y => (js.map fun j => cappedRow j m y.1 pre y.2.1 y.2.2).sum) :=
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

def liveTest (d : Inputs) (a : Direction) (m : ℤ) (v : Live) :=
  ((V.const _ v.stay).sub ((stayVec d a.b m).add (adjustVec d a.head a.more))).nonneg &&
  ((d.onheight.sub (V.const _ m)).gate
    ((V.const _ v.pre).sub ((pickVec d a.b m true).sub (feeVec d a)))).nonneg &&
  (((V.const _ m).sub d.onheight).gate
    ((V.const _ v.last).sub ((pickVec d a.b m false).sub (feeVec d a)))).nonneg

theorem liveTest_ok {d : Inputs} {a : Direction} {m : ℤ} {v : Live} (h : liveTest d a m v)
    (x : CutRow) (valid : ValidRow x) (on : x.live = true) (e B : ℤ) (he : 0 ≤ e)
    (hx : e ≤ x.excess) (lh : x.h ≤ B) (ub : B ≤ x.b) :
    a.b.surv m x + a.cost x ≤ v.stay ∧
    (m ≤ 3*e+2*B-26 → selected a.b m x true e B - a.fee x ≤ v.pre) ∧
    (3*e+2*B-26 ≤ m → selected a.b m x false e B - a.fee x ≤ v.last) := by
  obtain ⟨i,hi,eq⟩ := member (t:=(e,B)) valid on (in_labels he hx lh ub)
  simp only [liveTest,Bool.and_eq_true] at h
  have s := V.of_nonneg _ h.1.1 hi
  have p := V.of_nonneg _ h.1.2 hi
  have l := V.of_nonneg _ h.2 hi
  simp only [eq,sub_nonneg] at s p l
  have same (j : Slice) : cappedRow j m x false e B = cappedRow j m x false 0 0 := by simp [cappedRow]
  simp only [same] at s
  have stayEq (j : Slice) : row21 j m x false 0 0 = cappedRow j m x false 0 0 := rfl
  simp only [Bid.surv,selected,stayEq,Bid.host,hostBase,on,if_true,mul_zero,add_zero,Bool.false_eq_true,if_false]
  refine ⟨s,fun hit => ?_,fun hit => ?_⟩
  · simpa only [if_pos hit,sub_nonneg,if_true] using p
  · simpa only [if_pos hit,sub_nonneg,Bool.false_eq_true,if_false] using l

def degreeTest (a : Direction) (k : ℕ) (idle shift : ℤ) : Bool :=
  ((List.range 22).all fun i => decide (a.b.line (k+2) false i ≤ idle)) &&
  (a.head :: a.more).all fun l => decide (-(a.penalty:ℤ) ≤ l.slope) &&
    (List.range 22).all fun i => decide (a.b.line (k+2) true i ≤ shift + l.intercept + l.slope*i)

theorem degreeTest_ok {a : Direction} {k : ℕ} {idle shift : ℤ} (h : degreeTest a k idle shift) :
    (∀ i, i ≤ 21 → a.b.line (k+2) false i ≤ idle) ∧
    ∀ x : CutRow, x.live = true → ∀ i j : ℕ, i ≤ 21 → j ≤ 21 → (i:ℤ)+j ≤ x.width →
      a.b.line (k+2) true i + a.b.line (k+2) true j ≤
        2*shift + a.cost x + (a.penalty:ℤ)*Erdos151.Adaptive.Trial.bareGap x ((i:ℤ)+j) := by
  simp only [degreeTest,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] at h
  refine ⟨fun i hi => h.1 i (by omega),?_⟩
  intro x on i j di dj w
  have each (l : Line) (hl : l ∈ a.head :: a.more) : validLine a.b a.penalty (k+1) shift l :=
    ⟨(h.2 l hl).1,fun i hi => (h.2 l hl).2 i (by omega)⟩
  have pick (ls : List Line) : ∃ l ∈ a.head :: ls, adjust a.head ls x = l.cost x := by
    induction ls with
    | nil => exact ⟨_,List.mem_cons_self ..,rfl⟩
    | cons l ls ih =>
      rw [adjust]
      rcases le_total (l.cost x) (adjust a.head ls x) with ht|ht
      · exact ⟨l,by simp,min_eq_left ht⟩
      obtain ⟨r,hr,eq⟩ := ih
      exact ⟨r,by simp at hr ⊢; tauto,(min_eq_right ht).trans eq⟩
  obtain ⟨l,hl,eq⟩ := pick a.more
  rw [Direction.cost,eq]
  exact lineBound (each l hl) on di dj w

#print axioms liveTest_ok
#print axioms degreeTest_ok
end Erdos151.Cap21.Capped
