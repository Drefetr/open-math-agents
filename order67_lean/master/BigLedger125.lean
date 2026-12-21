import order67_lean.master.Fee125

/-! All possible degree populations in a large link. With two,
three or four heavy positions, charge the smaller common count
forced by a surviving position whenever every heavy is large. -/
namespace Erdos151.Order67.Master.Price125

def upper (d : Nat) : Int := (d:Int)-4

def raw (d c e f : Nat) : Int :=
  upper (min d 10)*c + upper (min d 11)*e + upper (min d 12)*f

def last (e f : Nat) := if 0 < f then 12 else if 0 < e then 11 else 10

def saving (d h e f : Nat) : Int := 7 - (h:Int) - (last e f - d : Nat)

def ceiling (d a b c e f : Nat) : Int :=
  let h := d-a
  let bound := raw d c e f
  if b = 0 ∧ h ≤ 4 then max (((d:Int)+h-10)*h) (bound - saving d h e f)
  else bound

def Allows (d a b c e f : Nat) : Prop :=
  2 ≤ d-a ∧ (d-a = 2 → b = 0 ∧ c = 0) ∧
  (d-a = 3 → 5 ≤ b + 2*c + 3*e + 4*f) ∧
  (d = 10 → d-a = 4 → 6 ≤ b + 2*c + 3*e + 4*f)

instance (d a b c e f : Nat) : Decidable (Allows d a b c e f) := by
  unfold Allows
  infer_instance

def check (d : Nat) : Bool :=
  (List.range (d+1)).all fun a =>
  (List.range (d-a+1)).all fun b =>
  (List.range (d-a-b+1)).all fun c =>
  (List.range (d-a-b-c+1)).all fun e =>
    let f := d-a-b-c-e
    decide (Allows d a b c e f →
      A - B*((d:Int)-8) + bigCost d a b c e f (ceiling d a b c e f) ≤ 0)

set_option maxHeartbeats 0
set_option maxRecDepth 4096
private theorem ten : check 10 = true := by decide +kernel
private theorem eleven : check 11 = true := by decide +kernel
private theorem twelve : check 12 = true := by decide +kernel

theorem paid {d a b c e f : Nat} {t : Int}
    (lo : 10 ≤ d) (hi : d ≤ 12) (eq : d = a + b + c + e + f)
    (ok : Allows d a b c e f) (cap : t ≤ ceiling d a b c e f) :
    A - B*((d:Int)-8) ≤ -bigCost d a b c e f t := by
  have table : check d = true := by
    rcases (show d = 10 ∨ d = 11 ∨ d = 12 by omega) with rfl|rfl|rfl
    · exact ten
    · exact eleven
    · exact twelve
  unfold check at table
  have ra := List.all_eq_true.mp table a (List.mem_range.mpr (by omega))
  have rb := List.all_eq_true.mp ra b (List.mem_range.mpr (by omega))
  have rc := List.all_eq_true.mp rb c (List.mem_range.mpr (by omega))
  have re := List.all_eq_true.mp rc e (List.mem_range.mpr (by omega))
  have pay := of_decide_eq_true re
  rw [show d-a-b-c-e = f by omega] at pay
  have line := pay ok
  have cost := Int.mul_le_mul_of_nonneg_left cap
    (show 0 ≤ v d - tri by unfold v tri; (repeat' split) <;> decide)
  unfold bigCost at line ⊢
  omega

end Erdos151.Order67.Master.Price125
