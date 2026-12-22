import order67_lean.lowerdensity.Prices
import order67_lean.lowerdensity.Double
import order67_lean.lowerdensity.Transfer

/-! Strict density is individual and independent of the prescribed-path
rank input. The two uses of that input occur only at the end. -/
namespace Erdos151.Order67.LowerDensity
open Reduction Exterior41 Lower33

variable {G Q : Host}

/-- The slack identity forces a square assignment at equality.
The cycle count then gives 2N ≤ 3F, contradicting N = 2F > 0. -/
theorem noEquality (k : K4Free G) (cap : Cap G) (w : Witness G Q)
    (test : PriceTests Q) (small : order Q ≤ 37) :
    (order Q : Int) ≠ 2 * exc Q := by
  intro eq
  have data := priceEquality k cap w test small eq
  have b := square_bound (k.mono (w.1.trans (marked_sub G))) w.2
    (fun x hx => by rcases data.degrees x hx with h|h <;> omega) data.tight
  have := twelve_of_witness k w
  omega

theorem individual (k : K4Free G) (cap : Cap G) (w : Witness G Q)
    (test : PriceTests Q) (small : order Q ≤ 37) :
    (order Q : Int) < 2 * exc Q := by
  have := weakPrice k cap w test
  have := noEquality k cap w test small
  omega

theorem even_exc (Q : Host) : exc Q = 2 * (edges Q - 4 * (order Q : Int)) := by
  unfold exc
  rw [twice_edges]
  omega

theorem floors (d : (order Q : Int) < 2 * exc Q) (lo : 24 ≤ order Q) :
    14 ≤ exc Q ∧ (28 ≤ order Q → 16 ≤ exc Q) ∧
    (32 ≤ order Q → 18 ≤ exc Q) ∧ (36 ≤ order Q → 20 ≤ exc Q) := by
  have := even_exc Q
  omega

theorem atMost37 (k : K4Free G) (cap : Cap G) (highs : 30 ≤ highCount G) :
    supportSize G ≤ 37 := by
  have := WitnessCore.supportSize_add_highCount_of (WitnessCore.lowSupport k cap)
  omega

/-- Restrict the price obligations to individual witnesses. -/
def LocalTests (G : Host) : Prop := ∀ Q, Witness G Q → PriceTests Q

theorem strict (k : K4Free G) (cap : Cap G) (small : supportSize G ≤ 37)
    (tests : LocalTests G) : Strict G :=
  fun Q w => individual k cap w (tests Q w)
    (Nat.le_trans (WitnessCore.order_le_supportSize w) small)

theorem fourteen (fl : WitnessCore.OrderFloor G 27) (den : Strict G) : Individual14 G := by
  intro Q w
  have lo : 27 ≤ order Q := fl Q w
  exact (floors (den Q w) (by omega)).1

/-- No path inequality is needed for spanning or inherited colourability. -/
theorem smallExcess (k : K4Free G) (cap : Cap G) (highs : 30 ≤ highCount G)
    (fl : WitnessCore.OrderFloor G 27) (tests : LocalTests G) (e : exc (J G) ≤ 20) :
    (∀ Q, Witness G Q → order Q = supportSize G) ∧
    (∀ x, active G x → Colourable (inherited G (fun y => y ≠ x))) := by
  have bound := atMost37 k cap highs
  have low := fourteen fl (strict k cap bound tests)
  exact ⟨span k fl bound low e,deleteActive k fl bound low e⟩

theorem atLeast18 (k : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (highs : 30 ≤ highCount G) (fl : WitnessCore.OrderFloor G 27) (tests : LocalTests G)
    (rank : RankBound G) : 18 ≤ exc (J G) := by
  have bound := atMost37 k cap highs
  exact Lower33.atLeast18 k bad fl rank (transfer k bad fl bound (strict k cap bound tests))

theorem skipMiddle (k : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (highs : 30 ≤ highCount G) (fl : WitnessCore.OrderFloor G 27) (tests : LocalTests G)
    (rank : RankBound G) (e : exc (J G) ≤ 18) :
    supportSize G ≤ 28 ∨ 32 ≤ supportSize G :=
  Lower33.skipMiddle k bad rank e (smallExcess k cap highs fl tests (by omega)).1

end Erdos151.Order67.LowerDensity
