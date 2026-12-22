import Order67G11CoreExcessAdjacent
import Order67G11CoreExcessSurface
import Order67G11CoreExcessData

/-! A critical core has at least 86 edges. Excess two is impossible
at maximum degree nine, and order 21 with a larger degree costs at least 87. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Excess
open scoped Classical
variable {n : Nat} {G Q : SimpleGraph (Fin n)}

theorem Critical.excess_four_of_max_nine (core : Critical G Q)
    (mx : ∀ x, Q.degree x ≤ 9) :
    8 * (active Q).card + 4 ≤ 2 * Q.edgeFinset.card := by
  by_contra! small
  obtain ⟨a,b,h⟩ := hubs_exist ⟨plan8,plan9,checked8,checked9⟩ core mx small
  by_cases ab : Q.Adj a b
  · exact h.adjacent_false ab
  · exact h.nonadj ab

theorem Critical.excess_four_of_twenty_one (core : Critical G Q)
    (order : (active Q).card = 21) :
    8 * (active Q).card + 4 ≤ 2 * Q.edgeFinset.card := by
  by_cases mx : ∀ x, Q.degree x ≤ 9
  · exact core.excess_four_of_max_nine mx
  push Not at mx
  obtain ⟨v,d⟩ := mx
  have hv : v ∈ active Q := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have := high_total core hv (by omega)
  omega

theorem Critical.eighty_six (core : Critical G Q) : 86 ≤ Q.edgeFinset.card := by
  have order := core.twenty_one
  by_cases eq : (active Q).card = 21
  · have := core.excess_four_of_twenty_one eq
    omega
  have low := sum_le_sum (s := active Q) (f := fun _ => 8)
    (g := fun x => Q.degree x) (fun x hx => core.positive x hx)
  rw [sum_const,smul_eq_mul,sum_degree_active] at low
  omega

#print axioms Critical.excess_four_of_max_nine
#print axioms Critical.excess_four_of_twenty_one
#print axioms Critical.eighty_six
end Erdos151.Order67.G11Core
