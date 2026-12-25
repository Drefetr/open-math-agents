import Order85High26Numerics
import Order85Numerics.Depth19

namespace Order85Numerics.High26.Depth19

def prices : Prices := ⟨259, 0, 255, 13, 143, 2, 243⟩

def potential : Potential 19 65 52 :=
  ⟨Order85Numerics.Depth19.certificate.rows, Order85Numerics.Depth19.certificate.checked⟩

def certificate : Certificate 19 prices where
  potential := potential
  margins := by
    apply margins_of_slices (b := 27) (by decide)
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Order85Numerics.High26.Depth19
