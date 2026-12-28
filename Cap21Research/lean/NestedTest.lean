import NestedRate
import NestedVector

namespace Erdos151.Cap21.Nested
open Erdos151.PriceCheck Erdos151.Cap21.Replay Word
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Contact (Axis)
set_option maxHeartbeats 2000000

open Reach (off Direction width cost gap price adjust minVec)
open Erdos151.Cap21.Paired (Line)

abbrev Permit := (s : ℕ) → Column true (fun y => localLimit s y.1)

def simple : Permit := fun s =>
  if h : s = 0 then (V.const _ 4096).cast (by intro i; simp [localLimit,h])
  else ⟨0,0,false,by simp⟩

def pass {f : ℕ → ℤ} (d : Inputs) (p : Permit) (r : Region) (v : V (size true) f) :=
  let q := (V.const _ ((r.q:ℤ)-8)).sub d.onexcess
  let u := Packed.onroom.sub (V.const _ r.bot)
  let l := (p r.s).sub (V.const _ (base179 r.k))
  (q.gate (u.gate (l.gate v))).nonneg

theorem pass_ok {f : ℕ → ℤ} {d : Inputs} {p : Permit} {r : Region} {v : V (size true) f}
    (h : pass d p r v) {i} (hi : i < size true)
    {x : CutRow} {e B : ℤ} (eq : lane true i = (x,e,B)) (on : x.live = true)
    (ok : r.allows x) : 0 ≤ f i := by
  obtain ⟨a,b,c⟩ := ok
  have z := V.of_nonneg _ h hi
  unfold space at b
  simp only [eq,CutRow.excess,on,if_true] at z
  split_ifs at z <;> omega

def offTest (d : Inputs) (a : Offer) (s : ℕ) (v : ℤ) :=
  ((V.const _ v).sub (((idleVec d a.dir.b s).add (V.mul a.dir.rate Reach.Packed.inactive)).add (offBonus d a))).nonneg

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
  simp only [eq,portion_eq no,sub_nonneg] at e
  simpa only [CutRow.excess,no,Bool.false_eq_true,if_false,mul_zero,add_zero,flag21,true_and,
    Nat.cast_add] using e


def lineOK (b : Bid) (fine : Bool) (p k : ℕ) (u : ℤ) (l : Line) :=
  -(p:ℤ) ≤ l.slope ∧ ∀ i : ℕ, i ≤ 21 → line b fine k true i ≤ u + l.intercept + l.slope*i

theorem lineBound {b : Bid} {fine : Bool} {p k : ℕ} {u : ℤ} {l : Line} (h : lineOK b fine p k u l)
    {x : CutRow} (on : x.live = true) {B : ℤ} {i j : ℕ} (di : i ≤ 21) (dj : j ≤ 21)
    (w : (i:ℤ)+j ≤ width x B) :
    line b fine k true i + line b fine k true j ≤
      2*u + price l x B + (p:ℤ)*gap x B ((i:ℤ)+j) := by
  have hi := h.2 i di
  have hj := h.2 j dj
  have nn : 0 ≤ gap x B ((i:ℤ)+j) := le_max_left _ _
  have fee := mul_nonneg (Int.natCast_nonneg p) nn
  unfold price
  split
  · rename_i neg
    have short : width x B-x.excess-1-((i:ℤ)+j) ≤ gap x B ((i:ℤ)+j) := by
      simp only [gap,width,CutRow.width,CutRow.d,CutRow.r,CutRow.excess,on,if_true]
      omega
    have a := mul_le_mul_of_nonneg_left short (neg_nonneg.mpr neg.le)
    have bnd := mul_le_mul_of_nonneg_right (neg_le.mp h.1) nn
    linarith only [a,bnd,hi,hj]
  · rename_i pos
    have a := mul_le_mul_of_nonneg_left w (le_of_not_gt pos)
    linarith only [hi,hj,a,fee]

def degreeTest (a : Direction) (fine : Bool) (k : ℕ) (idle shift : ℤ) : Bool :=
  ((List.range 22).all fun i => decide (line a.b fine k false i ≤ idle)) &&
  (a.head :: a.more).all fun l => decide (-(a.penalty:ℤ) ≤ l.slope) &&
    (List.range 22).all fun i => decide (line a.b fine k true i ≤ shift + l.intercept + l.slope*i)

theorem degreeTest_ok {a : Direction} {fine : Bool} {k : ℕ} {idle shift : ℤ} (h : degreeTest a fine k idle shift) :
    (∀ i, i ≤ 21 → line a.b fine k false i ≤ idle) ∧
    ∀ x : CutRow, x.live = true → ∀ B : ℤ, ∀ i j : ℕ, i ≤ 21 → j ≤ 21 → (i:ℤ)+j ≤ width x B →
      line a.b fine k true i + line a.b fine k true j ≤
        2*shift + Reach.cost a x B + (a.penalty:ℤ)*gap x B ((i:ℤ)+j) := by
  simp only [degreeTest,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] at h
  refine ⟨fun i hi => h.1 i (by omega),?_⟩
  intro x on B i j di dj w
  have each (l : Line) (hl : l ∈ a.head :: a.more) : lineOK a.b fine a.penalty k shift l :=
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
  rw [Reach.cost,eq]
  exact lineBound (each l hl) on di dj w

#print axioms degreeTest_ok
#print axioms off_ok
end Erdos151.Cap21.Nested
