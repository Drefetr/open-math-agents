import Order85High26Numerics
import Order85Numerics.Depth29

namespace Order85Numerics.High26.Depth29

def prices : Prices := ⟨158, 0, 153, 12, 73, 3, 140⟩

def potential : Potential 29 55 48 :=
  ⟨Order85Numerics.Depth29.certificate.rows, Order85Numerics.Depth29.certificate.checked⟩

def certificate : Certificate 29 prices where
  potential := potential
  margins := by
    apply margins_of_slices (b := 7) (by decide)
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Order85Numerics.High26.Depth29
