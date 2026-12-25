import Order85High19Numerics
import Order85High24Numerics.Depth22

namespace Order85Numerics.High19.Depth22

open Order85Numerics.High26 (Prices)
open Order85Numerics.High24 (Potential)

def prices : Prices := ⟨226, 1, 215, 15, 93, 4, 196⟩

def potential : Potential 22 60 56 :=
  Order85Numerics.High24.Depth22.potential

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
def certificate : Certificate 22 prices where
  potential := potential
  margins := by
    apply margins_of_slices (b := 21) (by decide)
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Order85Numerics.High19.Depth22
