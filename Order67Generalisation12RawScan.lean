import Order67Generalisation12CompactCheck
import Mathlib.Data.Nat.Choose.Basic

/-! Two finite G12 scans for inherited forbidden degree at most ten.

Use the all-root contact inequality before subtracting any high-pair correction.
The resulting score needs just the deletion and all-root terms. The zero entries
in the floor arrays are unreachable, as checked in the same scan as the scores.
-/
namespace Erdos151.Order67.G12

def rawStage67 : Stage :=
  ⟨13, 13, 67, 31, 2, 7, 0, 0, #[0, 0, 20461, 22748, 24081, 25519, 26704], false, false⟩

def rawStage60 : Stage :=
  ⟨13, 12, 60, 31, 3, 10, 0, 0, #[0, 16726, 17018, 19339, 20757, 21751], false, false⟩

def rawFloor (A : Stage) (q : Nat) : Int :=
  A.floors[min q (childMax A) - childBase A]?.getD 0

def rawScore (A : Stage) (d b k m w : Nat) : Int :=
  let h : Int := ↑(d - b)
  let r := ((A.n : Int) - 2 * (d : Int)) * (100 * (d : Int) - 31 * h) -
    2 * rawFloor A (A.n - 1 - d + k) + (138 * (A.s : Int) + 172) * (k : Int) +
    138 * (w : Int) + 2 * h * max 0 (100 * (d : Int) - 31 * h +
      31 * ((A.s : Int) - 5) - 100 * (A.s : Int))
  A.a * r + 100 * A.c * (2 * (((d : Int) - 1) * (b : Int) +
    ↑((d - b).choose 2) - (m : Int)) - (contactFloor A d b : Int))

private def checkRawRow (A : Stage) (qmin qmax : Nat) (lo hi : Int) (d b k : Nat) : Bool :=
  let q := A.n - 1 - d + k
  if b ≤ 10 ∧ q ≤ qmax then
    match linkProfile (d - b) k with
    | none => true
    | some (m, w) => decide (qmin ≤ q ∧ (q = qmin → 6 ≤ b) ∧
        rawScore A d b k m w ≤ if 6 ≤ b then hi else lo)
  else true

private def checkRaw (A : Stage) (qmin qmax : Nat) (lo hi : Int) : Bool :=
  (List.range (A.s + 1)).all fun d =>
    (List.range (d + 1)).all fun b =>
      (List.range (d - b + 1)).all (checkRawRow A qmin qmax lo hi d b)

private theorem raw_row_of_scan {A : Stage} {qmin qmax : Nat} {lo hi : Int}
    (ok : checkRaw A qmin qmax lo hi = true)
    {d b k m w : Nat} (hd : d ≤ A.s) (hb : b ≤ d) (hb10 : b ≤ 10)
    (hk : k ≤ d - b) (hp : linkProfile (d - b) k = some (m, w))
    (hq : A.n - 1 - d + k ≤ qmax) :
    qmin ≤ A.n - 1 - d + k ∧ (A.n - 1 - d + k = qmin → 6 ≤ b) ∧
      rawScore A d b k m w ≤ if 6 ≤ b then hi else lo := by
  have cut {n : Nat} {f : Nat → Bool} {j : Nat} (h : (List.range n).all f = true)
      (hj : j ≤ n - 1) (hn : 0 < n) : f j = true :=
    List.all_eq_true.mp h j (List.mem_range.mpr (by omega))
  have h₁ := @cut (A.s + 1) _ d ok (by omega) (by omega)
  have h₂ := @cut (d + 1) _ b h₁ (by omega) (by omega)
  have h₃ := @cut (d - b + 1) _ k h₂ (by omega) (by omega)
  simpa only [checkRawRow, if_pos (And.intro hb10 hq), hp, decide_eq_true_eq] using h₃

set_option maxRecDepth 180000
set_option maxHeartbeats 0

private theorem scan67 : checkRaw rawStage67 55 59 (-15904) 66054 = true := by decide
private theorem scan60 : checkRaw rawStage60 48 52 (-23760) 85892 = true := by decide

theorem raw_row67 {d b k m w : Nat} (hd : d ≤ 13) (hb : b ≤ d) (hb10 : b ≤ 10)
    (hk : k ≤ d - b) (hp : linkProfile (d - b) k = some (m, w))
    (hq : 66 - d + k ≤ 59) :
    55 ≤ 66 - d + k ∧ (66 - d + k = 55 → 6 ≤ b) ∧
      rawScore rawStage67 d b k m w ≤ if 6 ≤ b then 66054 else -15904 :=
  raw_row_of_scan scan67 hd hb hb10 hk hp hq

theorem raw_row60 {d b k m w : Nat} (hd : d ≤ 12) (hb : b ≤ d) (hb10 : b ≤ 10)
    (hk : k ≤ d - b) (hp : linkProfile (d - b) k = some (m, w))
    (hq : 59 - d + k ≤ 52) :
    48 ≤ 59 - d + k ∧ (59 - d + k = 48 → 6 ≤ b) ∧
      rawScore rawStage60 d b k m w ≤ if 6 ≤ b then 85892 else -23760 :=
  raw_row_of_scan scan60 hd hb hb10 hk hp hq

/-- Allow the extra orders reached by the elementary G11 calculation. -/
def wideStage67 : Stage :=
  ⟨13, 13, 67, 31, 11, 36, 0, 0, #[0, 0, 21550, 22750, 24060, 25160, 26200, 28350], false, false⟩

def wideStage60 : Stage :=
  { rawStage60 with floors := #[0, 16726, 17018, 19339, 20757, 21751, 23882] }

private theorem wide67 : checkRaw wideStage67 55 66 (-78884) 325339 = true := by decide
private theorem wide60 : checkRaw wideStage60 48 59 (-23760) 85892 = true := by decide

theorem wide_row67 {d b k m w : Nat} (hd : d ≤ 13) (hb : b ≤ d) (hb10 : b ≤ 10)
    (hk : k ≤ d - b) (hp : linkProfile (d - b) k = some (m, w))
    (hq : 66 - d + k ≤ 66) :
    55 ≤ 66 - d + k ∧ (66 - d + k = 55 → 6 ≤ b) ∧
      rawScore wideStage67 d b k m w ≤ if 6 ≤ b then 325339 else -78884 :=
  raw_row_of_scan wide67 hd hb hb10 hk hp hq

theorem wide_row60 {d b k m w : Nat} (hd : d ≤ 12) (hb : b ≤ d) (hb10 : b ≤ 10)
    (hk : k ≤ d - b) (hp : linkProfile (d - b) k = some (m, w))
    (hq : 59 - d + k ≤ 59) :
    48 ≤ 59 - d + k ∧ (59 - d + k = 48 → 6 ≤ b) ∧
      rawScore wideStage60 d b k m w ≤ if 6 ≤ b then 85892 else -23760 :=
  raw_row_of_scan wide60 hd hb hb10 hk hp hq

#print axioms wide_row67
#print axioms wide_row60
#print axioms raw_row67
#print axioms raw_row60
end Erdos151.Order67.G12
