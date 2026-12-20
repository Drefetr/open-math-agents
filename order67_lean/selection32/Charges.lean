import order67_lean.selection32.Basic
import order67_lean.selection32.Penalty

namespace Erdos151.Order67.Selection32
open Reduction Exterior41

noncomputable def highSum (G : Host) (f : V → Int) :=
  total (fun v => keep (highs G v) (f v))

/-- Actual insertion surplus. This may be negative at a seven-spoke step. -/
def surplus (s : V → Nat) (z : V → Fin 3 → Nat) (v : V) : Int :=
  (z v 0 : Int) + z v 1 + z v 2 - s v

end Erdos151.Order67.Selection32
