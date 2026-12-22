import order67_lean.master.Wide36Apply
import order67_lean.master.Low36Dispatch
import order67_lean.master.Wide36Band02x0x1360
import order67_lean.master.Wide36Band02x1360x1370
import order67_lean.master.Wide36Band02x1370x1380
import order67_lean.master.Wide36Band02x1380x1464
import order67_lean.master.Wide36Band11x0x1360
import order67_lean.master.Wide36Band11x1360x1370
import order67_lean.master.Wide36Band11x1370x1380
import order67_lean.master.Wide36Band11x1380x1464
import order67_lean.master.Wide36Band12x0x1360
import order67_lean.master.Wide36Band12x1360x1370
import order67_lean.master.Wide36Band12x1370x1380
import order67_lean.master.Wide36Band12x1380x1464

/-! Close all marked cuts of size at least eight in the range
22 through 32. At excess 22 all mixed cases use the same
support calculation, with a separate price for each width interval.
The only remaining possibility has all 36 highs pure. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices Wide36

private theorem ok02 : Cover 0 2 :=
  ⟨Band02x0x1360.check,
   Band02x1360x1370.check,
   Band02x1370x1380.check,
   Band02x1380x1464.check⟩

private theorem ok11 : Cover 1 1 :=
  ⟨Band11x0x1360.check,
   Band11x1360x1370.check,
   Band11x1370x1380.check,
   Band11x1380x1464.check⟩

private theorem ok12 : Cover 1 2 :=
  ⟨Band12x0x1360.check,
   Band12x1360x1370.check,
   Band12x1370x1380.check,
   Band12x1380x1464.check⟩


theorem exclude_many36 {G : Host} (a : Local) (l : Lower) (f : Facts G)
    (stop : NoSigning G) (done : Complete G) (eq : Reduction.highCount G = 36)
    (floor : WitnessCore.OrderFloor G 28) (hi : exc (J G) ≤ 32) (db : debt G ≤ 57)
    (many : 8 ≤ crossing G) (lo : 22 ≤ exc (J G)) : False := by
  obtain ⟨sz,pure⟩ := apply_cover a l f stop done eq floor hi db many lo ok02 ok11 ok12
  exact exclude_low36_many f l a stop done floor eq sz pure many lo hi db

#print axioms exclude_many36
end Erdos151.Order67.Master
