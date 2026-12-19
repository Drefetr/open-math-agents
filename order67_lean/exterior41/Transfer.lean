import order67_lean.exterior41.Rank

/-! Conditional upper entry without assuming an upper entry. -/

namespace Erdos151.Order67.Exterior41
open Reduction

/-- Supply the actual catalogue, or its projection to the three fields
used in the row score. The two obligations can be checked separately. -/
structure Inputs (G : Host) (rows : Catalogue) : Prop where
  privateGroups : ∀ Q, Witness G Q → order Q ≤ 26 → PrivateInput G Q
  failure : ∀ Q, Witness G Q → order Q ≤ 26 → AllCaps Q → Failure65 Q
  survival : ∀ Q, Witness G Q → order Q ≤ 26 → AllCaps Q → Starts Q → Covers rows Q
  prices : Nonpositive rows

variable {G Q : Host} {rows : Catalogue}

theorem order27 (h4 : K4Free G) (cap : Cap G) (room : Room G)
    (data : Inputs G rows) (w : Witness G Q) : 27 ≤ order Q := by
  by_cases small : order Q ≤ 26
  · have caps := common_caps h4 cap room w small (data.privateGroups Q w small)
    have k := h4.mono (w.1.trans (marked_sub G))
    have starts := loss_budget k w.2 caps small (data.failure Q w small caps)
    have n := nine w (minimum h4 w)
    exact (score_contradiction (by omega : 0 < order Q) (triangle_rank w.2)
      (data.survival Q w small caps starts) data.prices).elim
  · omega

theorem high40 (h4 : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (room : Room G) (data : Inputs G rows) : highCount G ≤ 40 := by
  obtain ⟨R,w⟩ := noncolourable_iff_witness.mp bad
  have := order27 h4 cap room data w
  have := order_add_high h4 cap w
  omega

theorem entry26 (h4 : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (h : 26 ≤ highCount G) (floor : ∀ R, Witness G R → 16 ≤ order R)
    (data : Inputs G rows) : highCount G ≤ 40 :=
  high40 h4 cap bad (room_of_16 h floor) data

theorem entry33 (h4 : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (h : 33 ≤ highCount G) (data : Inputs G rows) : highCount G ≤ 40 :=
  high40 h4 cap bad (room_of_33 h4 h) data

end Erdos151.Order67.Exterior41
