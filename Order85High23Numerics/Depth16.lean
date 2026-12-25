import Order85High23Numerics
import Order85High24Numerics.Depth16

namespace Order85Numerics.High23.Depth16

open Order85Numerics.High26 (Prices)
open Order85Numerics.High24 (Potential)

def prices : Prices := ⟨299, 0, 292, 14, 161, 4, 263⟩

def potential : Potential 16 68 56 :=
  Order85Numerics.High24.Depth16.potential

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
def certificate : Certificate 16 prices where
  potential := potential
  margins := by
    apply margins_of_slices (b := 33) (by decide)
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Order85Numerics.High23.Depth16
