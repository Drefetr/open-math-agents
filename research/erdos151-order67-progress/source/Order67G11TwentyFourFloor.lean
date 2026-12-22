import Order67G11StrongContact

/-! Two special contact bounds for roots with only bare incident edges. -/
namespace Erdos151.Order67.G11.TwentyFour

def floor (d b : Nat) : Nat :=
  if d = 11 ∧ b = 11 then 146
  else if d = 12 ∧ b = 12 then 164
  else G12.strongContactFloorAt 67 13 d b

theorem floor_ge (d b : Nat) : G12.strongContactFloorAt 67 13 d b ≤ floor d b := by
  unfold floor
  split
  · next h => rw [h.1,h.2]; decide
  · split
    · next h => rw [h.1,h.2]; decide
    · exact Nat.le_refl _

end Erdos151.Order67.G11.TwentyFour
