import Order85High26Numerics
import Order85Numerics.Depth31

namespace Order85Numerics.High26.Depth31

def prices : Prices := ⟨139, 0, 138, 12, 60, 1, 133⟩

def potential : Potential 31 53 48 :=
  ⟨Order85Numerics.Depth31.certificate.rows, Order85Numerics.Depth31.certificate.checked⟩

def certificate : Certificate 31 prices where
  potential := potential
  margins := by
    apply margins_of_slices (b := 3) (by decide)
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide +kernel

end Order85Numerics.High26.Depth31
