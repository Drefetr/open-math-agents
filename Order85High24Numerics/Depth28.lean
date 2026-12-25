import Order85High24Numerics
import Order85High26Numerics.Depth28

namespace Order85Numerics.High24.Depth28

open Order85Numerics.High26 (Prices)

def prices : Prices := ⟨166, 0, 162, 13, 70, 4, 142⟩

def potential : Potential 28 56 52 :=
  Potential.ofSix Order85Numerics.High26.Depth28.potential

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
def certificate : Certificate 28 prices where
  potential := potential
  margins := by
    apply margins_of_slices (b := 9) (by decide)
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Order85Numerics.High24.Depth28
