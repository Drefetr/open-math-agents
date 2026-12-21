import order67_lean.master.Conflict37

/-! Occurrence thresholds for the full-degree exterior. -/
namespace Erdos151.Order67.Master.PureSide.Wide

def need (n b t z i j : Nat) : Nat :=
  if b = 12 ∧ n ≤ i - t + (j - (b-t)) + z then z else 0

def supply (n t : Nat) : Nat :=
  if n = 10 ∧ t = 0 then 9 else if n = 10 ∧ t = 1 then 15 else
  if n = 11 ∧ t = 0 then 7 else if n+t ≤ 12 then 2 else 0

end Erdos151.Order67.Master.PureSide.Wide
