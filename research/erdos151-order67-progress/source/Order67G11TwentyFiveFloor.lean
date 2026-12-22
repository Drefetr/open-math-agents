import Order67G11TwentyFourFloor

/-! At pure roots the clipped lower bound counts the unused four-unit
allowance of each high outsider. The raw bound does not count that slack. -/
namespace Erdos151.Order67.G11.TwentyFive

def floor (d b t : Nat) : Nat :=
  if d = 10 ∧ b = 10 then (if t ≤ 4 then 124 else 122)
  else TwentyFour.floor d b

def clipped (d b t : Nat) : Nat :=
  if d = 10 ∧ b = 10 ∧ t ≤ 6 then 124
  else if d = 11 ∧ b = 11 ∧ t ≤ 6 then 148
  else if d = 12 ∧ b = 12 then 166
  else floor d b t

theorem low_eq {d b t : Nat} (low : b < 6) : clipped d b t = floor d b t := by
  unfold clipped
  split
  · omega
  split
  · omega
  split
  · omega
  rfl

theorem floor_le {d b t : Nat} : TwentyFour.floor d b ≤ floor d b t := by
  unfold floor
  split
  · next h =>
    rw [h.1,h.2]
    split <;> decide
  exact Nat.le_refl _

end Erdos151.Order67.G11.TwentyFive
