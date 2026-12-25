import Order85High23Numerics
import Order85High24Numerics.Depth31

namespace Order85Numerics.High23.Depth31

open Order85Numerics.High26 (Prices)
open Order85Numerics.High24 (Potential)

def prices : Prices := ⟨139, 0, 138, 12, 60, 1, 133⟩

def potential : Potential 31 53 48 :=
  Order85Numerics.High24.Depth31.potential

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
def certificate : Certificate 31 prices where
  potential := potential
  margins := by
    apply margins_of_slices (b := 3) (by decide)
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide +kernel

end Order85Numerics.High23.Depth31
