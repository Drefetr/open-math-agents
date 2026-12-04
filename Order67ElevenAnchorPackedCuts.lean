import Order67ElevenAnchorCutData
import Init.Data.List.FinRange

/-! Packed tests for the precomputed retained exchanges. -/
namespace Erdos151.Order67

/-- Bit `m` in entry `i` is bit `i` of the six-bit mask `m`. -/
def elevenMaskCoordinate : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | 5 => 18446744069414584320
  | _ => 0

def elevenPackedCutValid {z : Nat} (rows : Fin z → Nat) (c : ElevenRetainedCut) : Bool :=
  decide (z ≤ 6 ∧ c.d < 2^z ∧ c.size ≤ (List.finRange z).countP (fun v => c.d.testBit v.val) ∧
    c.keptMasks < 2^(2^z)) &&
  (List.finRange z).all fun i => (List.finRange z).all fun j =>
    if c.d.testBit i.val && c.d.testBit j.val && (rows i).testBit j.val then
      (c.d &&& rows i &&& rows j == 0) &&
      (((List.finRange z).any fun w => (rows w).testBit i.val && (rows w).testBit j.val) ||
        c.needs.contains (2^i.val ||| 2^j.val)) &&
      (c.keptMasks &&& elevenMaskCoordinate i.val &&& elevenMaskCoordinate j.val == 0)
    else true

end Erdos151.Order67
