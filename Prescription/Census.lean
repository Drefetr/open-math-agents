import Prescription.Block00
import Prescription.Block01
import Prescription.Block02
import Prescription.Block03
import Prescription.Block04
import Prescription.Block05
import Prescription.Block06
import Prescription.Block07
import Prescription.Block08
import Prescription.Block09
import Prescription.Block10
import Prescription.Block11
import Prescription.Block12
import Prescription.Block13
import Prescription.Block14
import Prescription.Block15

/-! Assembling the complete ten-position classification. -/
namespace Erdos151.Prescription

open Order67 Order67.Reduction Order67.Exterior41

theorem covered_all : Before bank 7365 := by
  apply block15
  apply block14
  apply block13
  apply block12
  apply block11
  apply block10
  apply block09
  apply block08
  apply block07
  apply block06
  apply block05
  apply block04
  apply block03
  apply block02
  apply block01
  apply block00
  intro i h
  omega

theorem complete_covered : Covered complete := by
  rw [← last_matrix]
  exact covered_all _ (by decide)

theorem ten_positions {K : Host} {W : Set67} (h4 : K4Free K)
    (f : Frame W) : Classified K W :=
  classify complete_covered h4 f

end Erdos151.Prescription
