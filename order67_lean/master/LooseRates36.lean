import order67_lean.master.BusyPoint36

/-! Three charges for frequently occupied double groups. -/
namespace Erdos151.Order67.Master.Spend36.Loose
open Reduction Exterior41 LowerPrices
open scoped Classical

def supplyV (t : Nat) : Int := if t = 0 then 9 else if t = 1 then 14 else if t = 2 then 6 else 0

def supplyW (t : Nat) : Int := if t = 0 then 9 else if t = 1 then 2 else 0

def supplyU (t : Nat) : Int := if t = 0 then 2 else 0

def demandV (k z : Nat) : Int := if k = 7 ∧ z = 3 then 3 else 0

def demandW (k z : Nat) : Int :=
  if k = 9 ∧ z = 2 then 2 else if k = 10 ∧ z = 1 then 1 else 0

def demandU (k z : Nat) : Int :=
  if k = 10 ∧ z = 2 then 2 else if k = 11 ∧ z = 1 then 1 else 0

def Covers (G : Host) (supply : Nat → Int) (demand : Nat → Nat → Int) : Prop :=
  Exterior41.total (fun x => keep (Reduction.bareDegree G x = 12)
    (demand (count (double35 G x)) (noContact G x))) ≤
  Exterior41.total (fun v => keep (active G v) (supply (highBare G v)))

end Erdos151.Order67.Master.Spend36.Loose
