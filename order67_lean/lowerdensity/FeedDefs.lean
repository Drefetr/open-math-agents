import order67_lean.lowerdensity.Arrows

/-! A feeder of a cycle position first hits the cycle at that position. -/
namespace Erdos151.Order67.LowerDensity
open Reduction Exterior41

variable {Q : Host}

inductive Feeds (a : Arrows Q) (x : V) (S : Set67) (y : V) : V → Prop
  | last {z} : Q.adj x z → ¬ S z → a.f x z = y → Feeds a x S y z
  | more {z} : Q.adj x z → ¬ S z → Feeds a x S y (a.f x z) → Feeds a x S y z

def Paid (a : Arrows Q) (x : V) (S : Set67) (y : V) : Prop :=
  S y ∧ 4 ≤ count (Feeds a x S y)

end Erdos151.Order67.LowerDensity
