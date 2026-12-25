import Order85High23Numerics
import Order85High24Numerics.Depth29

namespace Order85Numerics.High23.Depth29

open Order85Numerics.High26 (Prices)
open Order85Numerics.High24 (Potential)

def prices : Prices := ⟨158, 0, 153, 12, 73, 3, 140⟩

def potential : Potential 29 55 48 :=
  Order85Numerics.High24.Depth29.potential

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
def certificate : Certificate 29 prices where
  potential := potential
  margins := by
    apply margins_of_slices (b := 7) (by decide)
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Order85Numerics.High23.Depth29
