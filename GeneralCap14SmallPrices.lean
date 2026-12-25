import GeneralCap14Prices

/-!
One common set of coefficients for the six small support sizes.
The inactive price decreases by 4 times the reverse coefficient per
additional active position.
-/
namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

def inactivePrice (s : Nat) : Int := 18676 - 308*(s : Int)

def supportPrice (s : Nat) : CutPrice :=
  ⟨s,364,1092,1274,11,77,812,0,1826,155,15816,inactivePrice s⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem price27 : (supportPrice 27).valid = true := by decide +kernel
private theorem price28 : (supportPrice 28).valid = true := by decide +kernel
private theorem price29 : (supportPrice 29).valid = true := by decide +kernel
private theorem price30 : (supportPrice 30).valid = true := by decide +kernel
private theorem price31 : (supportPrice 31).valid = true := by decide +kernel
private theorem price32 : (supportPrice 32).valid = true := by decide +kernel

theorem supportPrice_checked {s : Nat} (lo : 27 ≤ s) (hi : s ≤ 32) :
    (supportPrice s).valid = true := by
  have : s = 27 ∨ s = 28 ∨ s = 29 ∨ s = 30 ∨ s = 31 ∨ s = 32 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl
  · exact price27
  · exact price28
  · exact price29
  · exact price30
  · exact price31
  · exact price32

end Erdos151.GeneralLower.PaidDeletion.DirectBand
