import Order85High26Numerics
import Order85Numerics.Depth30

namespace Order85Numerics.High26.Depth30

def prices : Prices := ⟨148, 0, 146, 13, 57, 1, 142⟩

def potential : Potential 30 54 52 :=
  ⟨Order85Numerics.Depth30.certificate.rows, Order85Numerics.Depth30.certificate.checked⟩

def certificate : Certificate 30 prices where
  potential := potential
  margins := by
    apply margins_of_slices (b := 5) (by decide)
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Order85Numerics.High26.Depth30
