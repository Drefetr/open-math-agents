import order67_lean.master.CutBounds
import order67_lean.master.Initial34
import order67_lean.master.FourLow
import order67_lean.master.OmitLoss
import order67_lean.master.Last33
import order67_lean.master.Lower
import order67_lean.master.History
import order67_lean.prices34.Full
import order67_lean.partition.Accounting
import order67_lean.partition.Advance
import order67_lean.partition.H35
import order67_lean.partition.H36
import order67_lean.partition.H38
import order67_lean.partition.H39

/-! Terminal inputs refer to the reduced host F on the original labels.
The incoming pair retains the original host G, including its own high count. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
open scoped Classical
variable {G F : Host}

structure Reduced (G F : Host) : Prop where
  original : Bad G
  originalLow : 33 ≤ Reduction.highCount G
  output : Threshold.Output G F
  facts : Facts F
  low : 33 ≤ Reduction.highCount F
  high : Reduction.highCount F ≤ 39
  order28 : WitnessCore.OrderFloor F 28

theorem Reduced.anchor (r : Reduced G F) (v : V)
    (p : degree F v = Reduction.bareDegree F v) (b : Reduction.bareDegree F v = 13) :
    Reduction.bareDegree F v - highBare F v ≤ 4 := by
  obtain ⟨k,c,_,_,_,_,_,_,_,_,stop,_⟩ := r.output
  exact fourLow k c stop v p b

/-- In the low-excess case there is no latitude to add a single extra
internal mark. In particular the assertion concerns every individual Q. -/
theorem exhaust (f : Facts F) (e : exc (J F) = 18) {Q : Host} (w : Witness F Q) :
    Q = J F := by
  have le := inside w
  have size := f.span (by omega) Q w
  have bound := f.individual Q w
  have eq := orderJ f.free
  unfold exc twice at bound e
  refine Graph.ext le ?_
  intro x y xy
  apply Classical.byContradiction
  intro no
  have := pairs_lt (P := Q.adj) (R := (J F).adj) (fun _ _ h => le h) xy no
  omega

structure Shape33 (F : Host) : Prop where
  size : supportSize F = 34
  tight : exc (J F) = 18
  noCross : crossing F = 0
  debtLo : 18 ≤ debt F
  debtHi : debt F ≤ 22
  pureFloor : 69 + debt F ≤ (pureX F : Int)
  widths : Selection.width F = 1362 ∨ Selection.width F = 1366 ∨ Selection.width F = 1370

def Gains33 (F : Host) : Prop :=
  ∀ x, high F x → 0 < Selection.r F x →
    4 * (ComparisonFloors.val Selection32.reduced12 (66-degree F x) : Int) +
      2 * omitGain (2 * (Selection.r F x : Int) - 5) +
      2 * neighbours F (fun v => (degree F v : Int) + Reduction.bareDegree F v) x
      ≤ Selection.width F

end Erdos151.Order67.Master
