import Order85High26Numerics
import Order85Numerics.Depth27

namespace Order85Numerics.High26.Depth27

def prices : Prices := ⟨174, 0, 171, 13, 76, 2, 161⟩

def potential : Potential 27 57 52 :=
  ⟨Order85Numerics.Depth27.certificate.rows, Order85Numerics.Depth27.certificate.checked⟩

def certificate : Certificate 27 prices where
  potential := potential
  margins := by
    apply margins_of_slices (b := 11) (by decide)
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Order85Numerics.High26.Depth27
