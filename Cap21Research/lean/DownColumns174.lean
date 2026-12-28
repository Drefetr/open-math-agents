import DownColactive
import DownColinactive

/-! Pointwise checks on every legitimate pair of current labels.
The upper bound on a preterminal row must hold for both values of
the large-loss indicator. -/
namespace Erdos151.Cap21.Down
open Erdos151.PriceCheck Erdos151.Cap21.Replay
open Erdos151.GeneralLower.PaidDeletion.DirectBand Word
open Erdos151.Cap19 (Slice Bounds)
open Erdos151.Cap21.Paired (Line feeVec validLine)
set_option maxHeartbeats 3000000

open Reach (off Direction width cost gap price adjust lineBound drop links minVec offTest)

open Priority (slice stay selected stayVec pickVec height)

def offTest (d : Inputs) (a : Offer) (s : ℕ) (v : ℤ) :=
  ((V.const _ v).sub (((idleVec d a.dir.b s).add (V.mul a.dir.rate Reach.Packed.inactive)).add (V.mul a.localRate Packed.inactive))).nonneg

theorem off_ok {d : Inputs} {a : Offer} {s : ℕ} {v : ℤ}
    (h : offTest d a s v) (x : CutRow) (valid : ValidRow x) (no : x.live = false) :
    off a.dir s x + bonus a x ≤ v := by
  obtain ⟨i,hi,eq⟩ := member (t:=(0,0)) valid no (by simp)
  have e := V.of_nonneg _ h hi
  have same : a.dir.b.off s x = idleValue a.dir.b s (x,0,0) := by
    simp [Bid.off,Bid.host,hostBase,idleValue, CutRow.excess,CutRow.inactiveAt,CutRow.inactiveCharge,
      CutRow.hitAt,CutRow.hitCharge,CutRow.markFlow,no,sub_eq_add_neg,add_assoc]
    ring
  unfold off bonus
  rw [same]
  exact sub_nonneg.mp (by simpa only [eq] using e)

def liveTest (d : Inputs) (a : Offer) (m : ℤ) (v : Live) :=
  let gain := V.mul a.localRate Packed.active
  let pre := height.sub (V.const _ m)
  let final := (V.const _ m).sub height
  ((V.const _ v.stay).sub (((stayVec d a.dir m).add gain).add (minVec d a.dir.head a.dir.more))).nonneg &&
  (pre.gate ((V.const _ v.pre).sub ((pickVec d a.dir m true true).add gain))).nonneg &&
  (pre.gate ((V.const _ v.pre).sub ((pickVec d a.dir m true false).add gain))).nonneg &&
  (pre.gate (final.gate ((V.const _ v.last).sub ((pickVec d a.dir m false false).add gain)))).nonneg

theorem liveTest_ok {d : Inputs} {a : Offer} {m : ℤ} {v : Live} (h : liveTest d a m v)
    (x : CutRow) (valid : ValidRow x) (on : x.live = true) (e B : ℤ) (he : 0 ≤ e)
    (hx : e ≤ x.excess) (lh : x.h ≤ B) (ub : B ≤ x.b) :
    stay a.dir m x B + bonus a x + cost a.dir x B ≤ v.stay ∧
    (m ≤ 2*e+B → ∀ bad, selected a.dir m x true bad e B + bonus a x - a.dir.toDirection.fee x ≤ v.pre) ∧
    (2*e+B = m → selected a.dir m x false false e B + bonus a x - a.dir.toDirection.fee x ≤ v.last) := by
  obtain ⟨i,hi,eq⟩ := member (t:=(e,B)) valid on (in_labels he hx lh ub)
  simp only [liveTest,Bool.and_eq_true] at h
  have s := V.of_nonneg _ h.1.1.1 hi
  have p := V.of_nonneg _ h.1.1.2 hi
  have q := V.of_nonneg _ h.1.2 hi
  have l := V.of_nonneg _ h.2 hi
  have same (j : Slice) : slice j m x false false e B = slice j m x false false 0 B := by simp [slice]
  simp only [eq,sub_nonneg,same] at s p q l
  push_cast at p q l
  simp only [stay,selected,bonus,Bid.host,hostBase,on,if_true,mul_zero,add_zero,Bool.false_eq_true,if_false]
  refine ⟨s,fun hit bad => ?_,fun hit => ?_⟩
  · rw [add_sub_right_comm]
    cases bad
    · simpa only [if_pos hit,sub_nonneg,if_true,Bool.false_eq_true,if_false] using q
    · simpa only [if_pos hit,sub_nonneg,if_true] using p
  · rw [add_sub_right_comm]
    simpa only [hit,le_refl,same,sub_nonneg,if_true,Bool.false_eq_true,if_false] using l

def degreeTest (a : Direction) (k : ℕ) (idle shift : ℤ) : Bool :=
  ((List.range 22).all fun i => decide (a.b.line (k+5) false i ≤ idle)) &&
  (a.head :: a.more).all fun l => decide (-(a.penalty:ℤ) ≤ l.slope) &&
    (List.range 22).all fun i => decide (a.b.line (k+5) true i ≤ shift + l.intercept + l.slope*i)

theorem degreeTest_ok {a : Direction} {k : ℕ} {idle shift : ℤ} (h : degreeTest a k idle shift) :
    (∀ i, i ≤ 21 → a.b.line (k+5) false i ≤ idle) ∧
    ∀ x : CutRow, x.live = true → ∀ B : ℤ, ∀ i j : ℕ, i ≤ 21 → j ≤ 21 → (i:ℤ)+j ≤ width x B →
      a.b.line (k+5) true i + a.b.line (k+5) true j ≤
        2*shift + cost a x B + (a.penalty:ℤ)*gap x B ((i:ℤ)+j) := by
  simp only [degreeTest,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] at h
  refine ⟨fun i hi => h.1 i (by omega),?_⟩
  intro x on B i j di dj w
  have each (l : Line) (hl : l ∈ a.head :: a.more) : validLine a.b a.penalty (k+4) shift l :=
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
end Erdos151.Cap21.Down
