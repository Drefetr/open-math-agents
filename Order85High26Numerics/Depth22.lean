import Order85High26Numerics
import Order85Numerics.Depth22

namespace Order85Numerics.High26.Depth22

def prices : Prices := ⟨226, 1, 215, 16, 82, 4, 196⟩

def potential : Potential 22 60 60 :=
  ⟨Order85Numerics.Depth22.certificate.rows, Order85Numerics.Depth22.certificate.checked⟩

def certificate : Certificate 22 prices where
  potential := potential
  margins := by
    apply margins_of_slices (b := 21) (by decide)
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Order85Numerics.High26.Depth22
