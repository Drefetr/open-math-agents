import Order67G11CoreDiamond
import Order67G11CoreSixTotal

/-! A shorter critical excess bound using just the light-diamond obstruction
and the eight- and nine-position scans. -/
namespace Erdos151.Order67.G11Core.Critical
open Finset SimpleGraph
open scoped Classical

variable {n : Nat} {G Q : SimpleGraph (Fin n)}

theorem excess_six (c : Critical G Q) :
    8*(active Q).card + 6 ≤ 2*Q.edgeFinset.card :=
  Six.core_excess_six c (fun {_ _ _ _} => c.no_all_light_diamond)

theorem eighty_seven (c : Critical G Q) : 87 ≤ Q.edgeFinset.card := by
  have := c.excess_six
  have := c.twenty_one
  omega

#print axioms excess_six
#print axioms eighty_seven
end Erdos151.Order67.G11Core.Critical
