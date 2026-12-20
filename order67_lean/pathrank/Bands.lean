import order67_lean.pathrank.Main

/-! Split the two historical consumers. The order-26 case is independent
of both and is included explicitly when assembling the full inequality. -/
namespace Erdos151.Order67.PathRank
open Reduction Exterior41 Lower33

variable {G : Host}

def Band (G : Host) (a b : Nat) (f : Int) : Prop :=
  ∀ Q, Witness G Q → a ≤ order Q → order Q ≤ b → exc Q ≤ f → Inputs Q

theorem exclude16 (k : K4Free G) (cap : Cap G) (data : Band G 27 31 16)
    (Q : Host) (w : Witness G Q) (lo : 27 ≤ order Q) (top : order Q ≤ 31)
    (hi : exc Q ≤ 16) : False := by
  have := individual k cap w (by omega) top (by omega) (data Q w lo top hi)
  omega

theorem exclude18 (k : K4Free G) (cap : Cap G) (data : Band G 29 31 18)
    (Q : Host) (w : Witness G Q) (lo : 29 ≤ order Q) (top : order Q ≤ 31)
    (hi : exc Q ≤ 18) : False := by
  have := individual k cap w (by omega) top hi (data Q w lo top hi)
  omega

theorem firstBand (k : K4Free G) (cap : Cap G) (data : Band G 27 31 16)
    (bad : ¬ Colourable (marked G)) (floor27 : WitnessCore.OrderFloor G 27)
    (density : (supportSize G : Int) < 2 * exc (J G)) : 18 ≤ exc (J G) := by
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp bad
  have lo : 27 ≤ order Q := floor27 Q w
  have top : order Q ≤ supportSize G := WitnessCore.order_le_supportSize w
  have le := exc_le k w
  have even : exc (J G) = 2 * edges (J G) - 8 * (order (J G) : Int) := by
    unfold exc
    rw [twice_edges]
  apply Int.le_of_not_gt
  intro h
  exact exclude16 k cap data Q w lo (by omega) (by omega)

theorem secondBand (k : K4Free G) (cap : Cap G) (data : Band G 29 31 18)
    (bad : ¬ Colourable (marked G)) (e : exc (J G) ≤ 18)
    (span : ∀ Q, Witness G Q → order Q = supportSize G) :
    supportSize G ≤ 28 ∨ 32 ≤ supportSize G := by
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp bad
  have eq := span Q w
  have le := exc_le k w
  apply Classical.byContradiction
  intro h
  exact exclude18 k cap data Q w (by omega) (by omega) (by omega)

/-- Disjoint bands sufficient for the entire target, including 26.
Parity handles F=17 and the inequality already holds at (28,18). -/
theorem rankOfBands (k : K4Free G) (cap : Cap G)
    (small : Band G 26 28 16) (large : Band G 29 31 18) : RankBound G := by
  intro Q w lo top hi
  by_cases n : 29 ≤ order Q
  · exact individual k cap w lo top hi (large Q w n top hi)
  by_cases h : exc Q ≤ 16
  · exact individual k cap w lo top hi (small Q w lo (by omega) h)
  have even : exc Q = 2 * edges Q - 8 * (order Q : Int) := by
    unfold exc
    rw [twice_edges]
  omega

end Erdos151.Order67.PathRank
