import PairFit178

/-! Reduce the pointwise obligations to certified 48-bit columns. -/
namespace Erdos151.Cap21.Paired
open Erdos151.PriceCheck Erdos151.Cap21.Replay
open Erdos151.GeneralLower.PaidDeletion.DirectBand Word
open Erdos151.Cap19 (Slice Bounds)

def lineVec (d : Inputs) (l : Line) : Column true (fun y => l.cost y.1) :=
  let w : Column true (fun y => if l.slope < 0 then y.1.width-y.1.excess-1 else y.1.width) :=
    if h : l.slope < 0 then
      ((d.onwidth.sub d.onexcess).sub (V.const _ 1)).cast (by intro i; simp [h])
    else d.onwidth.cast (by intro i; simp [h])
  (V.const _ (2*l.intercept)).add (V.scale l.slope w)

def adjustVec (d : Inputs) (h : Line) (ls : List Line) :
    Column true (fun y => adjust h ls y.1) :=
  match ls with
  | [] => (lineVec d h).cast (by intro i; simp [adjust])
  | l::rest =>
    ((lineVec d l).neg.maxV (adjustVec d h rest).neg).neg.cast (by
      intro i; simp only [adjust]; omega)

def feeVec (d : Inputs) (a : Direction) : Column true (fun y => a.fee y.1) :=
  (V.mul (2*a.b.paid) (d.ontax.sub d.ontwice)).cast (by
    intro i; simp [Direction.fee])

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
    (m ≤ 3*e+2*B-26 → a.b.selected m x true e B - a.fee x ≤ v.pre) ∧
    (3*e+2*B-26 ≤ m → a.b.selected m x false e B - a.fee x ≤ v.last) := by
  obtain ⟨i,hi,eq⟩ := member (t:=(e,B)) valid on (in_labels he hx lh ub)
  simp only [liveTest,Bool.and_eq_true] at h
  have s := V.of_nonneg _ h.1.1 hi
  have p := V.of_nonneg _ h.1.2 hi
  have l := V.of_nonneg _ h.2 hi
  simp only [eq,sub_nonneg] at s p l
  have same (j : Slice) : row21 j m x false e B = row21 j m x false 0 0 := by simp [row21]
  simp only [same] at s
  simp only [Bid.surv,Bid.selected,Bid.host,hostBase,on,if_true,mul_zero,add_zero,Bool.false_eq_true,if_false]
  refine ⟨s,fun hit => ?_,fun hit => ?_⟩
  · simpa only [if_pos hit,sub_nonneg,if_true] using p
  · simpa only [if_pos hit,sub_nonneg,Bool.false_eq_true,if_false] using l

def degreeTest (a : Direction) (k : ℕ) (idle shift : ℤ) : Bool :=
  ((List.range 22).all fun i => decide (a.b.line (k+1) false i ≤ idle)) &&
  (a.head :: a.more).all fun l => decide (-(a.penalty:ℤ) ≤ l.slope) &&
    (List.range 22).all fun i => decide (a.b.line (k+1) true i ≤ shift + l.intercept + l.slope*i)

theorem degreeTest_ok {a : Direction} {k : ℕ} {idle shift : ℤ} (h : degreeTest a k idle shift) :
    (∀ i, i ≤ 21 → a.b.line (k+1) false i ≤ idle) ∧
    ∀ x : CutRow, x.live = true → ∀ i j : ℕ, i ≤ 21 → j ≤ 21 → (i:ℤ)+j ≤ x.width →
      a.b.line (k+1) true i + a.b.line (k+1) true j ≤
        2*shift + a.cost x + (a.penalty:ℤ)*Erdos151.Adaptive.Trial.bareGap x ((i:ℤ)+j) := by
  simp only [degreeTest,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] at h
  refine ⟨fun i hi => h.1 i (by omega),?_⟩
  intro x on i j di dj w
  have each (l : Line) (hl : l ∈ a.head :: a.more) : validLine a.b a.penalty k shift l :=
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
end Erdos151.Cap21.Paired
