import order67_lean.r13prices.R13Interface
open Erdos151.Order67.R13
def fixture : Rate := fun a b k i =>
  if (a,b,k,i) = (0,3,2,0) then 11950251
  else if (a,b,k,i) = (3,0,2,3) then 74081967 else 0
example : other 314573023 = 3 ∧ code 314573023 = 2 ∧ common 314573023 = 2 ∧
    supply 314573023 = 2 ∧ demand 314573023 = 3 ∧
    charge fixture 8 314573023 = -62131716 ∧ charge fixture 11 232 = 62131716 ∧
    links [232,232] = 4 ∧ net fixture 11 [232,232] = 124263432 := by decide +kernel
#print axioms joinInputs
