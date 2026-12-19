import order67_lean.prices34.Full

/- Standalone exact type checks. This file is outside the public import chain. -/
open Erdos151.Order67.Prices34

example : ∀ p : Point,
    p ∈ points ↔ ∃ r ∈ masks, r.atX p.x = p ∧ r.bits.testBit p.x = true := point_iff

example : ∀ s : Step, (∀ c, enumerated s c → s.card.low ≤ s.card.score c) ∧
    ∃ c, enumerated s c ∧ s.card.score c = s.card.low := minimum

example : ∀ {p : Point} {b : Int}, p ∈ pilot → 0 ≤ b → b ≤ 27 →
    (b ≤ 27 → Realizes price01 p b (Listed price01Blocks)) →
    (b ≤ 6 → Realizes price02 p b (Listed price02Blocks)) → False := @pilot_exclusion

example : ∀ {p : Point}, p ∈ points → ∀ {b : Int}, Supports enumerated p b → False :=
  @table_exclusion

example : ∀ {G : Type} {eligible : G → Prop}
    (cell : G → Point) (bare : G → Int)
    (den : G → Step → Int) (cols : G → Step → List Nat),
    (∀ g, eligible g → ∃ r ∈ masks, r.atX (cell g).x = cell g) →
    (∀ g, eligible g → ∀ r ∈ masks, r.atX (cell g).x = cell g →
      r.bits.testBit (cell g).x = true) →
    (∀ g, eligible g → 0 ≤ bare g ∧ bare g ≤ (cell g).initial) →
    (∀ g, eligible g → ∀ s ∈ route (cell g), bare g ≤ s.card.cap →
      Incidence s.card (cell g) (bare g) (den g s) (cols g s) (enumerated s)) →
    (∀ g, eligible g → ∀ s ∈ route (cell g), bare g ≤ s.card.cap →
      ((cols g s).length : Int) ≤ 13000 * den g s) →
    ∀ g, ¬ eligible g := @exclude_with_tables
