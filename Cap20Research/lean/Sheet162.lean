import Axes162

namespace Erdos151.Cap20.Replay
open Erdos151.PriceCheck
open Erdos151.Cap19 (Slice Bounds)
open Erdos151.Cap20

-- The coefficients of the target are constant once the peak is fixed.
def coefficients (js : List Slice) (m : ℤ) : ℤ × ℤ :=
  match js with
  | [] => (0,0)
  | j :: rest =>
    let z := coefficients rest m
    if m < j.r then (j.c+j.t+j.cs+j.ts+z.1, j.cs+j.ts+z.2) else z

theorem coeff_eq (js : List Slice) (m l e : ℤ) :
    (js.map fun j => j.value m l l e).sum =
    (coefficients js m).1*l-(coefficients js m).2*e := by
  induction js with
  | nil => simp [coefficients]
  | cons j js ih =>
    rw [List.map_cons,List.sum_cons,ih,coefficients,Erdos151.Cap19.Slice.value]
    split <;> push_cast <;> ring

def targetK (b : Bid) (m : ℤ) := 3*(b.f:ℤ)+b.root+b.energy+(coefficients b.cuts m).1
def targetJ (b : Bid) (m : ℤ) := (b.energy:ℤ)+(coefficients b.cuts m).2

theorem target_eq (b : Bid) (s k : ℕ) (m : ℤ) :
    b.target s k m = targetK b m * base162 k - targetJ b m * discount162 s k + b.reserve*19 := by
  unfold Bid.target targetK targetJ
  rw [coeff_eq]
  ring

structure Sheet where
  bid : Bid
  offMask : ℕ
  liveMask : ℕ
  degMask : ℕ
  idle : ℕ
  stay : ℕ
  pre : ℕ
  last : ℕ
  d0 : ℕ
  d1 : ℕ
  K : ℕ
  J : ℕ

def get (word i : ℕ) : ℤ := ((word >>> (48*i) % 281474976710656 : ℕ):ℤ) - 100000000000000
def has (mask i : ℕ) : Bool := (mask >>> i) % 2 == 1

namespace Sheet
def live (a : Sheet) (i : ℕ) : Live := ⟨get a.stay i,get a.pre i,get a.last i⟩
def deg (a : Sheet) (k : ℕ) : Degree := ⟨get a.d0 k,get a.d1 k⟩
def bounds (a : Sheet) (s k i : ℕ) : Bounds :=
  ⟨get a.stay i,get a.pre i,get a.last i,get a.idle s,get a.d0 k,get a.d1 k⟩

def checkIdle (a : Sheet) (d : Inputs) (s : ℕ) : Bool :=
  !has a.offMask s || idleCheck d a.bid s (get a.idle s)
def checkLive (a : Sheet) (d : Inputs) (i : ℕ) : Bool :=
  let m := (i:ℤ)-21
  !has a.liveMask i || (liveCheck d a.bid m (a.live i) &&
    decide (get a.K i = targetK a.bid m) && decide (get a.J i = targetJ a.bid m))
def checkDegree (a : Sheet) (k : ℕ) : Bool :=
  !has a.degMask k || degreeAt model162 a.bid.toBid k (a.deg k)

structure Valid (a : Sheet) (d : Inputs) : Prop where
  idle : (List.range 163).all (a.checkIdle d)
  live : (List.range 34).all (a.checkLive d)
  degree : (List.range 143).all a.checkDegree

def wins (a : Sheet) (s k i : ℕ) : Bool :=
  has a.offMask s && has a.liveMask i && has a.degMask k &&
    decide (total162 (a.bounds s k i) s k <
      get a.K i * base162 k - get a.J i * discount162 s k + a.bid.reserve*19)

theorem sound {a : Sheet} {d : Inputs} (v : Valid a d) {s k i : ℕ}
    (hs : s < 163) (hk : k < 143) (hi : i < 34) (w : a.wins s k i) :
    ∃ b : Bid, ∃ l, b.fits s k ((i:ℤ)-21) l := by
  simp only [wins,Bool.and_eq_true,decide_eq_true_eq] at w
  obtain ⟨⟨⟨off,on⟩,deg⟩,budget⟩ := w
  have H := List.all_eq_true.mp v.idle s (List.mem_range.mpr hs)
  have L := List.all_eq_true.mp v.live i (List.mem_range.mpr hi)
  have D := List.all_eq_true.mp v.degree k (List.mem_range.mpr hk)
  simp only [checkIdle,off,Bool.not_true,Bool.false_or] at H
  simp only [checkLive,on,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at L
  simp only [checkDegree,deg,Bool.not_true,Bool.false_or] at D
  rw [L.1.2,L.2,← target_eq] at budget
  have line (j : ℕ) (hj : j ≤ 20) :
      a.bid.line k false j ≤ get a.d0 k ∧ a.bid.line k true j ≤ get a.d1 k := by
    unfold degreeAt at D
    have e := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp D j (in_interval (Nat.zero_le j) hj))
    exact ⟨of_decide_eq_true e.1,of_decide_eq_true e.2⟩
  refine ⟨a.bid,a.bounds s k i,⟨idle_ok H,?_,?_,?_,fun j h => (line j h).1,
    fun j h => (line j h).2,budget⟩⟩
  · intro x vx hx
    have := vx.2.2.2.2 hx
    exact (live_ok L.1.1 x vx hx 0 x.h le_rfl
      (by simp only [Erdos151.GeneralLower.PaidDeletion.DirectBand.CutRow.excess,hx,if_true]; omega)
      le_rfl (by exact_mod_cast Nat.sub_le _ _)).1
  · intro x vx hx e B he ex hB Bx
    exact (live_ok L.1.1 x vx hx e B he ex hB Bx).2.1
  · intro x vx hx e B he ex hB Bx
    exact (live_ok L.1.1 x vx hx e B he ex hB Bx).2.2
end Sheet

abbrev Selector := ℕ → Sheet
def ValidSelect (select : Selector) : Prop := ∀ j, ∃ d, (select j).Valid d

def rowCheck (select : Selector) (word s k : ℕ) : Bool :=
  (List.range 34).all fun i => (select ((word >>> (7*i))%128)).wins s k i

def GoodRow (s k : ℕ) : Prop :=
  ∀ m : ℤ, -21 ≤ m → m ≤ 12 → ∃ b : Bid, ∃ l, b.fits s k m l

theorem row_of_check (select : Selector) (word s k : ℕ)
    (hs : s < 163) (hk : k < 143) (h : rowCheck select word s k) (valid : ValidSelect select) : GoodRow s k := by
  intro m lo hi
  let i := (m+21).toNat
  have p : i < 34 := by unfold i; omega
  have w := List.all_eq_true.mp h i (List.mem_range.mpr p)
  obtain ⟨d,v⟩ := valid ((word >>> (7*i))%128)
  rw [show m = (i:ℤ)-21 by unfold i; omega]
  exact Sheet.sound v hs hk p w

#print axioms row_of_check
end Erdos151.Cap20.Replay
