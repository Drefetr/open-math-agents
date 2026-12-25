import Order85High19Numerics
import Order85High24Numerics.Depth27

namespace Order85Numerics.High19.Depth27

open Order85Numerics.High26 (Prices)
open Order85Numerics.High24 (Potential)

def prices : Prices := ⟨174, 0, 171, 13, 76, 2, 161⟩

def potential : Potential 27 57 52 :=
  Order85Numerics.High24.Depth27.potential

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
def certificate : Certificate 27 prices where
  potential := potential
  margins := by
    apply margins_of_slices (b := 11) (by decide)
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Order85Numerics.High19.Depth27
