import order67_lean.adapters.Graph
import order67_lean.exterior41.Selection

/-! The original safe-set and capped-host formulations are equivalent.
Only the presentation of the graph changes. -/

namespace Erdos151.Order67.Endpoint25

open Exterior41 (Host)
open Adapters (ofSimple toSimple highCountOn SafeOn)

/-- The same implicit graph and argument order as in the historical theorem. -/
def SafeThrough (k : Nat) : Prop :=
  ∀ {G : SimpleGraph (Fin 67)}, G.CliqueFree 4 → highCountOn G ≤ k →
    ∃ T : Finset (Fin 67), 14 ≤ T.card ∧ SafeOn G T

theorem transport_iff (k : Nat) :
    SafeThrough k ↔
      ∀ G : Host, Reduction.K4Free G → Reduction.Cap G → Reduction.highCount G ≤ k → False := by
  constructor
  · intro safe G free cap count
    let H := toSimple G
    have back : ofSimple H = G := Adapters.ofSimple_toSimple G
    rw [← back] at free cap count
    rw [Adapters.highCount_eq] at count
    exact (Adapters.cap_iff_no_fourteen H).mp ((Adapters.cap_iff H).mp cap)
      (safe ((Adapters.k4free_iff H).mp free) count)
  · intro exclude G free count
    apply Classical.byContradiction
    intro miss
    have cap := (Adapters.cap_iff G).mpr ((Adapters.cap_iff_no_fourteen G).mpr miss)
    exact exclude (ofSimple G) ((Adapters.k4free_iff G).mpr free) cap
      ((Adapters.highCount_eq G).trans_le count)

/-- Parameter-only application. No historical object is imported here. -/
theorem fromSafe25
    (safe : ∀ {G : SimpleGraph (Fin 67)}, G.CliqueFree 4 → highCountOn G ≤ 25 →
      ∃ T : Finset (Fin 67), 14 ≤ T.card ∧ SafeOn G T) :
    ∀ G : Host, Reduction.K4Free G → Reduction.Cap G → Reduction.highCount G ≤ 25 → False :=
  (transport_iff 25).mp @safe

/-- The missing interval has precisely the original-graph hypotheses in
the first argument of Threshold.combine. -/
theorem lower33_iff (safe : SafeThrough 25) :
    (∀ G : Host, Reduction.K4Free G → Reduction.Cap G →
      ¬ Reduction.Colourable (Reduction.marked G) → 33 ≤ Reduction.highCount G) ↔
    (∀ G : Host, Reduction.K4Free G → Reduction.Cap G →
      ¬ Reduction.Colourable (Reduction.marked G) → 26 ≤ Reduction.highCount G →
      Reduction.highCount G ≤ 32 → False) := by
  constructor
  · intro lower G free cap bad _ upper
    exact Nat.not_lt_of_ge (lower G free cap bad) (Nat.lt_succ_of_le upper)
  · intro rest G free cap bad
    have low : 26 ≤ Reduction.highCount G := Nat.lt_of_not_ge (fromSafe25 safe G free cap)
    exact Nat.lt_of_not_ge (rest G free cap bad low)

end Erdos151.Order67.Endpoint25
