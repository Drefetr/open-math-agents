import Mathlib.Data.Nat.Bitwise

/-! Numeric support checks. Each word lookup counts one group of four bits. -/
namespace Erdos151.Order67.RankTwelveWord

def pop4 (m : Nat) : Nat := (0x4332322132212110 >>> (4*(m%16))) % 16

def pop13 (m : Nat) : Nat :=
  pop4 m + pop4 (m >>> 4) + pop4 (m >>> 8) + (if m.testBit 12 then 1 else 0)

def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumBelow f n + f n

def anyBelow (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => p n || anyBelow p n

theorem anyBelow_of_mem {p : Nat → Bool} {n k : Nat} (hk : k < n) (h : p k = true) :
    anyBelow p n = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · simp [anyBelow,ih hlt]
    · simp [anyBelow,h]

def row (a : Array Nat) (i : Nat) : Nat := a[i]?.getD 0

def independent (a : Array Nat) (s : Nat) : Bool :=
  !anyBelow (fun i => s.testBit i && decide (row a i &&& s ≠ 0)) 13

def maxOK (a cap : Array Nat) (s : Nat) : Bool :=
  independent a s && decide (pop13 s ≤ 12) && decide (sumBelow (fun i =>
    if s.testBit i then 7 - (row cap i - pop13 (row a i)) else 2 - pop13 (row a i &&& s)) 13 ≤ 2)

def designatedMax (a cap : Array Nat) : Bool :=
  anyBelow (fun t => maxOK a cap (t ||| 7680)) 512

end Erdos151.Order67.RankTwelveWord
