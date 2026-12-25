import Order85High26Numerics
import Order85Numerics.Depth28

namespace Order85Numerics.High26.Depth28

def prices : Prices := ⟨166, 0, 162, 13, 70, 4, 142⟩

def potential : Potential 28 56 52 :=
  ⟨Order85Numerics.Depth28.certificate.rows, Order85Numerics.Depth28.certificate.checked⟩

def certificate : Certificate 28 prices where
  potential := potential
  margins := by
    apply margins_of_slices (b := 9) (by decide)
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Order85Numerics.High26.Depth28
