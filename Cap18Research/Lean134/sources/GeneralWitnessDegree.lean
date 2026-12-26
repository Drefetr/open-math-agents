import Critical
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

open Finset Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical

variable {n : Nat} {G Q : SimpleGraph (Fin n)} {P : Finset (Fin n)}

theorem degree_eq (G : SimpleGraph (Fin n)) (v : Fin n) :
    graphDegree G v = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  rfl

end Erdos151.GeneralLower.PaidDeletion.DirectBand
