import WitnessOrder.Actual
import WitnessOrder.Ceilings
import GeneralWitness16

/-!
# Independent critical-witness floors at cap fourteen

The exterior controls the weights of a small supported subgraph.
Failure of the blue prescription at its stars then rules it out.
This argument is independent of the exclusion by payment and width.
-/

namespace Erdos151.GeneralLower

open Erdos151.GeneralContactEstimates Order27

variable {n : ℕ} {G Q : SimpleGraph (Fin n)}

/-- Either the support has order at least 27 or at most 58 vertices
are exterior to the support. No global noncolourability is required. -/
theorem minimal_order_or_exterior (k : G.CliqueFree 4) (cap : graphCap G 14)
    (sub : Q ≤ G) (m : Minimal Q) : 27 ≤ order Q ∨ n ≤ order Q + 58 := by
  by_cases short : n ≤ order Q + 58
  · exact .inr short
  have free := k.anti sub
  exact .inl (order_of_limits free m (limits_of_exterior k cap sub
    (fun _ hx => minimum free m hx) (by omega)))

theorem minimal_order_twenty_seven (lo : 85 ≤ n) (k : G.CliqueFree 4)
    (cap : graphCap G 14) (sub : Q ≤ G) (m : Minimal Q) : 27 ≤ order Q := by
  have := minimal_order_or_exterior k cap sub m
  omega

theorem order_floor_twenty_seven (lo : 85 ≤ n) (k : G.CliqueFree 4)
    (cap : graphCap G 14) : OrderFloor G 27 :=
  fun _ w => minimal_order_twenty_seven lo k cap (fun _ _ e => (w.1 e).1) w.2

/-- The pair (27,16) uses the intrinsic excess theorem at its newly
proved order threshold. Neither result uses the scalar contact estimate. -/
theorem cap14_witness_floors (lo : 85 ≤ n) (k : G.CliqueFree 4)
    (cap : graphCap G 14) :
    OrderFloor G 27 ∧ ∀ Q, Witness G Q → 16 ≤ exc Q := by
  have q := order_floor_twenty_seven lo k cap
  exact ⟨q,excess_sixteen_of_order_floor k q⟩

end Erdos151.GeneralLower
