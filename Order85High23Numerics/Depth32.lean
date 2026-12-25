import Order85High23Numerics
import Order85High24Numerics.Depth32

namespace Order85Numerics.High23.Depth32

open Order85Numerics.High26 (Prices)
open Order85Numerics.High24 (Potential)

def prices : Prices := ⟨132, 0, 129, 13, 44, 2, 121⟩

def potential : Potential 32 52 52 :=
  Order85Numerics.High24.Depth32.potential

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
def certificate : Certificate 32 prices where
  potential := potential
  margins := by
    apply margins_of_slices (b := 1) (by decide)
    intro i hi
    rcases (show i = 0 by omega) with rfl <;> decide +kernel

end Order85Numerics.High23.Depth32
