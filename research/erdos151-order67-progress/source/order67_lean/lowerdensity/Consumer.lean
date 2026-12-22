import order67_lean.lowerdensity.Main
import order67_lean.lowerdensity.Residual

/-! Exact interfaces, numerical boundaries, and trust audit. -/
namespace Erdos151.Order67.LowerDensity
open Reduction Exterior41
open Lower33 (RankBound exc J)
variable {G Q : Host}

example : K4Free G → Witness G Q → ∀ S : Set67, (∃ x, support Q x ∧ S x) →
    (∃ x, support Q x ∧ ¬ S x) → 8 ≤ mass Q S (complement S) := cutEight

example : K4Free G → WitnessCore.OrderFloor G 27 → supportSize G ≤ 37 →
    Witness G Q → (∃ v, active G v ∧ ¬ support Q v) → exc Q + 8 ≤ exc (J G) := omittedGain

example : K4Free G → WitnessCore.OrderFloor G 27 → supportSize G ≤ 37 →
    (∀ R, Witness G R → 14 ≤ exc R) → exc (J G) ≤ 20 →
    ∀ R, Witness G R → order R = supportSize G := span

example : K4Free G → WitnessCore.OrderFloor G 27 → supportSize G ≤ 37 →
    Individual14 G → exc (J G) ≤ 20 →
    ∀ x, active G x → Colourable (inherited G (fun y => y ≠ x)) := deleteActive

example : K4Free G → Cap G → Witness G Q → PriceTests Q →
    760 * (order Q : Int) ≤ 1524 * exc Q := weakPrice

example : K4Free Q → Minimal Q → (∀ v, support Q v → degree Q v ≤ 9) →
    triangles Q = edges Q → 2 * (order Q : Int) ≤ 3 * exc Q := square_bound

example : Tables → K4Free G → Cap G → Witness G Q → order Q ≤ 37 →
    760 * (order Q : Int) ≤ 1524 * exc Q ∧ (order Q : Int) < 2 * exc Q :=
  Tables.density

example : K4Free G → ¬ Colourable (marked G) → WitnessCore.OrderFloor G 27 →
    supportSize G ≤ 37 → (∀ R, Witness G R → (order R : Int) < 2 * exc R) →
    (supportSize G : Int) < 2 * exc (J G) := transfer

example : K4Free G → Cap G → ¬ Colourable (marked G) → 30 ≤ highCount G →
    WitnessCore.OrderFloor G 27 → LocalTests G → RankBound G → 18 ≤ exc (J G) := atLeast18

example : K4Free G → Cap G → ¬ Colourable (marked G) → 30 ≤ highCount G →
    WitnessCore.OrderFloor G 27 → LocalTests G → RankBound G → exc (J G) ≤ 18 →
    supportSize G ≤ 28 ∨ 32 ≤ supportSize G := skipMiddle

example : K4Free G → ¬ Colourable (marked G) → WitnessCore.OrderFloor G 27 →
    RankBound G → exc (J G) ≤ 18 → supportSize G ≤ 28 ∨ 32 ≤ supportSize G := skipDirect

-- A weak price alone leaves this numerical point. Its slack is exactly 64.
example : (760 : Int)*32 ≤ 1524*16 ∧ 1524*16 - 760*32 = 64 ∧ ¬ (32 < 2*16 : Prop) :=
  by decide

example (k : K4Free G) (cap : Cap G) (w : Witness G Q) (t : PriceTests Q)
    (n : order Q = 32) (f : exc Q = 16) : False := by
  have := noEquality k cap w t (by omega)
  omega

-- The bare omitted-witness arithmetic stops here. This is no existence claim.
example : ¬ (∀ f e : Int, 14 ≤ f → f + 8 ≤ e → 22 < e) := by
  intro h
  have := h 14 22 (by decide) (by decide)
  omega

example (k : K4Free G) (cap : Cap G) (highs : 30 ≤ highCount G)
    (fl : WitnessCore.OrderFloor G 27) (t : LargeTests G) (rank : RankBound G)
    (e : exc (J G) = 22) (w : Witness G Q) : support Q = active G :=
  span24 k cap highs fl t rank (by omega) w

-- The first eight-link has two mandatory heavy positions. Dropping its
-- conditions must expose an over-budget mask to the checker.
set_option maxRecDepth 4096 in
example : Small.check ⟨Small.link0.rows,[],[]⟩ = false := by decide +kernel

#print axioms cutEight
#print axioms crossingCharge
#print axioms crossingGain
#print axioms omittedGain
#print axioms support_eq
#print axioms span
#print axioms deleteActive
#print axioms transfer
#print axioms liveGain
#print axioms liveSpan
#print axioms deleteLive
#print axioms liveTransfer
#print axioms liveWeak
#print axioms orientation
#print axioms Arrows.forbidPair
#print axioms double_paid
#print axioms ring_count
#print axioms square_bound
#print axioms ofRaw
#print axioms slackIdentity
#print axioms slackBound
#print axioms localSlack
#print axioms weakPrice
#print axioms priceEquality
#print axioms noEquality
#print axioms individual
#print axioms floors
#print axioms strict
#print axioms smallExcess
#print axioms atLeast18
#print axioms skipMiddle
#print axioms Small.checked
#print axioms Small.nineLocal
#print axioms Ten.checked
#print axioms Ten.branch_sound
#print axioms Ten.numberBase
#print axioms Ten.tenTest
#print axioms Tables.density
#print axioms Tables.live
#print axioms individual18
#print axioms span24
#print axioms delete24
#print axioms skipDirect
#print axioms original
#print axioms Residual.sound
#print axioms Residual.audit32
#print axioms Residual.audit36
#print axioms Residual.distinct
#print axioms Residual.exclude
#print axioms Residual.noCovered

end Erdos151.Order67.LowerDensity
