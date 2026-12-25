import Order85High23Numerics
import Order85High24Numerics.Depth30

namespace Order85Numerics.High23.Depth30

open Order85Numerics.High26 (Prices)
open Order85Numerics.High24 (Potential)

def prices : Prices := ⟨148, 0, 146, 13, 57, 1, 142⟩

def potential : Potential 30 54 52 :=
  Order85Numerics.High24.Depth30.potential

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
def certificate : Certificate 30 prices where
  potential := potential
  margins := by
    apply margins_of_slices (b := 5) (by decide)
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Order85Numerics.High23.Depth30
