import Order67G11ExtendedTerms

/-! Write the pure-root improvements as increments to the rate
already subtracted in the local check. The unmodified thresholds
for ten, eleven and twelve are 124, 138 and 162. -/
namespace Erdos151.Order67.G11.Extended

def clipPlus (strong10 extra10 : Bool) (d b t : Nat) : Nat :=
  if d = b then
    if b = 10 then
      if extra10 ∧ t ≤ 4 then 4 else if strong10 ∧ t ≤ 6 then 2 else 0
    else if b = 11 then 8 else if b = 12 then 4 else 0
  else 0

def rawPlus (d b _ : Nat) : Nat := if d = 13 ∧ 9 ≤ b then 2 else 0

end Erdos151.Order67.G11.Extended
