import order67_lean.r13prices.Membership

/-! Small independent tests on the real data. The probe uses a synthetic orientation. -/
namespace Erdos151.Order67.R13
open Exterior41

example : A = 7426554 ∧ C = 27834010 := by decide +kernel
example : rates 0 1 33 0 = -2707379 ∧ rates 1 0 33 0 = 0 ∧
    rates 0 1 33 10 = 0 ∧ rates 0 1 1048609 0 = 0 ∧ rates 1000 0 0 1 = 0 := by
  decide +kernel
example : pay rates 3 0 2 2 = 0 ∧ pay rates 3 0 2 3 = 74081967 ∧
    pay rates 3 0 2 10 = pay rates 3 0 2 9 ∧
    charge rates 8 314573022 = 11950251 ∧ charge rates 8 314573023 = -62131716 ∧
    charge rates 11 232 = 62131716 := by decide +kernel
example : ¬tokenOK 12 (packToken 4 (packCode 0 0 0 0 9) 9 9) := by
  intro h
  have bad : ¬ digit (code (packToken 4 (packCode 0 0 0 0 9) 9 9)) 4 ≤ 8 := by decide +kernel
  exact bad ((token_digits h).2.2.2.2 4 (by decide))

private def first8 : List Nat :=
  [1700,1700,1700,1700,104860900,104860900,104860900,104860900]

theorem first8_mem : (8, first8) ∈ filteredRows := by
  apply mem_filteredRows.mpr
  left
  exact ⟨block8_0, List.mem_cons_self .., 0, by decide +kernel, by decide +kernel⟩

private def badRate : Rate := fun a b k i =>
  if (a,b,k,i) = (0,1,33,0) then 30000000 else rates a b k i

example : links first8 = 20 ∧ net rates 8 first8 = -10829516 ∧
    A + C * (links first8 - 3*8) + net rates 8 first8 = -114739002 ∧
    A + C * (links first8 - 3*8) + net badRate 8 first8 = 16090514 := by
  decide +kernel

theorem mutation_rejected : ¬ Nonpositive (book filteredRows badRate) := by
  intro hyp
  have h := hyp 8 (links first8) (net badRate 8 first8) ⟨first8, first8_mem, rfl, rfl⟩
  exact (by decide +kernel :
    ¬ A + C * (links first8 - 3*(8 : Int)) + net badRate 8 first8 ≤ 0) h

example : deck8.check ⟨1,4095⟩ = false := by decide +kernel
example : deck8.check ⟨1,1⟩ = false := by decide +kernel
example : deck8.check ⟨0,1⟩ = false := by decide +kernel
example : (deck12.expand []).length ≠ 22 := by decide +kernel
example : deck8.check block8_0 && deck9.check block9_0 && deck10.check block10_0 &&
    deck11.check block11_0 && deck12.check block12_0 := by decide +kernel

end Erdos151.Order67.R13
