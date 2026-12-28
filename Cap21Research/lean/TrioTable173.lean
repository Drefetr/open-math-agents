import TrioColumns173

/-! The five peak-dependent fields each have 37 lanes. Only the
    support, deletion count and peak entries used by a selector need
    proofs. The underlying row and degree domains are always complete. -/
namespace Erdos151.Cap21.Nested.Trio
open Erdos151.PriceCheck Erdos151.Cap21.Replay Word
open Erdos151.Cap19 (Bounds)
open Reach (budget)

theorem budget_eq (b : Bid) (s k : ℕ) (m : ℤ) :
    budget b s k m = targetK b m * base179 k - (b.energy:ℤ) * discount179 s k + b.reserve*19 := by
  unfold budget targetK
  rw [coeff_eq]
  ring

def readAt (x : ℤ) (i : ℕ) : ℤ := digit x i - 10000000000

structure Table where
  dir : Offer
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

def checkLive (a : Table) (p : Permit) (d : Inputs) (i : ℕ) : Bool :=
  let m := (i:ℤ)+3
  decide (digit a.mask i ≠ 1) || (liveTest p d a.dir m (a.live i) &&
    decide (readAt a.K i = targetK a.dir.dir.b m) && decide (readAt a.J i = (a.dir.dir.b.energy:ℤ)))

def checkOff (a : Table) (d : Inputs) (s : ℕ) :=
  !has a.support s || offTest d a.dir s (readAt a.off s)

def checkDeg (a : Table) (k : ℕ) :=
  !has a.deletions k || degreeTest a.dir.dir a.dir.fine k (readAt a.idle k) (readAt a.shift k)

structure Valid (a : Table) (d : Inputs) (p : Permit) : Prop where
  funds : a.dir.dir.penalty ≤ 2*a.dir.dir.b.paid
  off : (List.range 174).all (a.checkOff d)
  live : (List.range 37).all (a.checkLive p d)
  deg : (List.range 154).all a.checkDeg

theorem sound {p : Permit} {a : Table} {d : Inputs} (v : a.Valid d p) {s k i : ℕ}
    (hs : s ≤ 173) (hk : 20+k ≤ s) (hi : i < 37)
    (off : has a.support s) (deg : has a.deletions k) (peak : digit a.mask i = 1)
    (win : total (a.bounds s k i) s k <
      readAt a.K i * base179 k - readAt a.J i * discount179 s k + a.dir.dir.b.reserve*19 -
        24*(s:ℤ)*a.dir.dir.b.f + (a.dir.dir.rate:ℤ)*(40*(173-s:ℕ)) - (a.dir.dir.counter:ℤ)*((s-20-k)/11:ℕ) + extra a.dir s) :
    Fits a.dir s k ((i:ℤ)+3) (a.bounds s k i) := by
  have H := List.all_eq_true.mp v.off s (List.mem_range.mpr (by omega))
  have L := List.all_eq_true.mp v.live i (List.mem_range.mpr hi)
  have D := List.all_eq_true.mp v.deg k (List.mem_range.mpr (by omega))
  simp only [checkOff,off,Bool.not_true,Bool.false_or] at H
  simp only [checkLive,peak,ne_eq,not_true_eq_false,decide_false,Bool.false_or,
    Bool.and_eq_true,decide_eq_true_eq] at L
  simp only [checkDeg,deg,Bool.not_true,Bool.false_or] at D
  rw [L.1.2,L.2,← budget_eq] at win
  refine ⟨v.funds,off_ok H,?_,?_,?_,(degreeTest_ok D).1,(degreeTest_ok D).2,win⟩
  · intro x vx hx allowed B hB Bx
    have := vx.2.2.2.2 hx
    exact (liveTest_ok L.1.1 x vx hx allowed 0 B le_rfl
      (by simp only [Erdos151.GeneralLower.PaidDeletion.DirectBand.CutRow.excess,hx,if_true]; omega)
      hB Bx).1
  · intro x vx hx allowed e B he ex hB Bx
    exact (liveTest_ok L.1.1 x vx hx allowed e B he ex hB Bx).2.1
  · intro x vx hx allowed e B he ex hB Bx
    exact (liveTest_ok L.1.1 x vx hx allowed e B he ex hB Bx).2.2

#print axioms sound
end Table
end Erdos151.Cap21.Nested.Trio
