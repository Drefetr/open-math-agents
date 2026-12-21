import order67_lean.master.BusyConflict35

/-! Account for conflicts among the outsiders of a pure neighbourhood.
A conflict is a bare pair or a triangle with one of the anchors. The
total internal bare degree and the general pair count are ordered. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices
open scoped Classical
open private Pure.single from order67_lean.lowerprices.Pure

def pair (G : Host) (x u v : V) : Prop := Busy35.blocks G x u v

def low (G : Host) (x : V) : Set67 := Pay.lowOut G x

def singles (G : Host) (x : V) : Set67 :=
  fun u => Pay.lowOut G x u ∧ Pay.B G x u = 1

noncomputable def j (G : Host) (x : V) : Nat :=
  count fun u => singles G x u ∧ ∃ y, Reduction.Bare G x y ∧ ¬ high G y ∧ Reduction.Bare G u y

noncomputable def pairs (G : Host) (x : V) (S T : Set67) : Int :=
  Exterior41.total fun u => keep (S u) (count fun v => T v ∧ pair G x u v)

noncomputable def B (G : Host) : Int :=
  Exterior41.total fun v => keep (¬ high G v) ((Reduction.bareDegree G v : Int) - highBare G v)

noncomputable def doubles (G : Host) (x : V) : Set67 :=
  fun y => Reduction.Bare G x y ∧ count (Pure.single G x y) = 2

end Erdos151.Order67.Master.Conflict37
