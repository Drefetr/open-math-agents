import CappedColumns177

/-! The five peak-dependent fields each have 37 lanes. Only the
    support, deletion count and peak entries used by a selector need
    proofs. The underlying row and degree domains are always complete. -/
namespace Erdos151.Cap21.Capped
open Erdos151.PriceCheck Erdos151.Cap21.Replay Word
open Erdos151.Cap19 (Bounds)

open Erdos151.Cap21.Paired (Direction)

theorem budget_eq (b : Bid) (s k : ℕ) (m : ℤ) :
    budget b s k m = targetK b m * base179 k - (b.energy:ℤ) * discount179 s k + b.reserve*19 := by
  unfold budget targetK
  rw [coeff_eq]
  ring

def readAt (x : ℤ) (i : ℕ) : ℤ := digit x i - 2000000000

structure Table where
  dir : Direction
  support : ℕ
  deletions : ℕ
  mask : ℤ
  stay : ℤ
  pre : ℤ
  last : ℤ
  K : ℤ
  J : ℤ
  off : ℤ
  idle : ℤ
  shift : ℤ

namespace Table

def live (a : Table) (i : ℕ) : Live := ⟨readAt a.stay i,readAt a.pre i,readAt a.last i⟩
def bounds (a : Table) (s k i : ℕ) : Bounds :=
  ⟨readAt a.stay i,readAt a.pre i,readAt a.last i,readAt a.off s,readAt a.idle k,readAt a.shift k⟩

def checkLive (a : Table) (d : Inputs) (i : ℕ) : Bool :=
  let m := (i:ℤ)-23
  decide (digit a.mask i ≠ 1) || (liveTest d a.dir m (a.live i) &&
    decide (readAt a.K i = targetK a.dir.b m) && decide (readAt a.J i = (a.dir.b.energy:ℤ)))

def checkOff (a : Table) (d : Inputs) (s : ℕ) :=
  !has a.support s || idleCheck d a.dir.b s (readAt a.off s)

def checkDeg (a : Table) (k : ℕ) :=
  !has a.deletions k || degreeTest a.dir k (readAt a.idle k) (readAt a.shift k)

structure Valid (a : Table) (d : Inputs) : Prop where
  funds : a.dir.funded
  off : (List.range 178).all (a.checkOff d)
  live : (List.range 37).all (a.checkLive d)
  deg : (List.range 158).all a.checkDeg

theorem sound {a : Table} {d : Inputs} (v : a.Valid d) {s k i : ℕ}
    (hs : s ≤ 177) (hk : 20+k ≤ s) (hi : i < 37)
    (off : has a.support s) (deg : has a.deletions k) (peak : digit a.mask i = 1)
    (win : total (a.bounds s k i) s k <
      readAt a.K i * base179 k - readAt a.J i * discount179 s k + a.dir.b.reserve*19 -
        8*(s:ℤ)*a.dir.b.f) :
    Fits a.dir s k ((i:ℤ)-23) (a.bounds s k i) := by
  have H := List.all_eq_true.mp v.off s (List.mem_range.mpr (by omega))
  have L := List.all_eq_true.mp v.live i (List.mem_range.mpr hi)
  have D := List.all_eq_true.mp v.deg k (List.mem_range.mpr (by omega))
  simp only [checkOff,off,Bool.not_true,Bool.false_or] at H
  simp only [checkLive,peak,ne_eq,not_true_eq_false,decide_false,Bool.false_or,
    Bool.and_eq_true,decide_eq_true_eq] at L
  simp only [checkDeg,deg,Bool.not_true,Bool.false_or] at D
  rw [L.1.2,L.2,← budget_eq] at win
  refine ⟨v.funds,idle_ok H,?_,?_,?_,(degreeTest_ok D).1,(degreeTest_ok D).2,win⟩
  · intro x vx hx
    have := vx.2.2.2.2 hx
    exact (liveTest_ok L.1.1 x vx hx 0 x.h le_rfl
      (by simp only [Erdos151.GeneralLower.PaidDeletion.DirectBand.CutRow.excess,hx,if_true]; omega)
      le_rfl (by exact_mod_cast Nat.sub_le _ _)).1
  · intro x vx hx e B he ex hB Bx
    exact (liveTest_ok L.1.1 x vx hx e B he ex hB Bx).2.1
  · intro x vx hx e B he ex hB Bx
    exact (liveTest_ok L.1.1 x vx hx e B he ex hB Bx).2.2

#print axioms sound
end Table
end Erdos151.Cap21.Capped
