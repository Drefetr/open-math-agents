import order67_lean.prices34.Pilot
import Price03
import Price04
import Price05
import Price06
import Price07
import Price08
import Price09
import Price10
import Price11
import Price12
import Price13
import Price14

namespace Erdos151.Order67.Prices34
open Certificates

def blocks : (s : Step) → List (Block s.card)
  | .p01 => price01Blocks
  | .p02 => price02Blocks
  | .p03 => price03Blocks
  | .p04 => price04Blocks
  | .p05 => price05Blocks
  | .p06 => price06Blocks
  | .p07 => price07Blocks
  | .p08 => price08Blocks
  | .p09 => price09Blocks
  | .p10 => price10Blocks
  | .p11 => price11Blocks
  | .p12 => price12Blocks
  | .p13 => price13Blocks
  | .p14 => price14Blocks

def enumerated (s : Step) : Nat → Prop := Listed (blocks s)

theorem enumerated_iff (s : Step) (c : Nat) :
    enumerated s c ↔ c ∈ occurrences (blocks s) := by
  simp only [enumerated, Listed, occurrences, List.mem_flatMap]

theorem columns_checked (s : Step) (c : Nat) (h : enumerated s c) :
    s.card.good c = true := listed_good h

theorem column_count (s : Step) : (occurrences (blocks s)).length = s.card.count := by
  rw [occurrences_length]
  cases s with
  | p01 => exact price01Count
  | p02 => exact price02Count
  | p03 => exact price03Count
  | p04 => exact price04Count
  | p05 => exact price05Count
  | p06 => exact price06Count
  | p07 => exact price07Count
  | p08 => exact price08Count
  | p09 => exact price09Count
  | p10 => exact price10Count
  | p11 => exact price11Count
  | p12 => exact price12Count
  | p13 => exact price13Count
  | p14 => exact price14Count

theorem witness_listed (s : Step) : enumerated s s.card.witness := by
  cases s with
  | p01 => exact price01Attains
  | p02 => exact price02Attains
  | p03 => exact price03Attains
  | p04 => exact price04Attains
  | p05 => exact price05Attains
  | p06 => exact price06Attains
  | p07 => exact price07Attains
  | p08 => exact price08Attains
  | p09 => exact price09Attains
  | p10 => exact price10Attains
  | p11 => exact price11Attains
  | p12 => exact price12Attains
  | p13 => exact price13Attains
  | p14 => exact price14Attains

theorem total_count :
    ((plans.flatMap Plan.steps).map (fun s => (occurrences (blocks s)).length)).sum = 182488 := by
  simp only [column_count]
  decide +kernel

theorem minimum (s : Step) :
    (∀ c, enumerated s c → s.card.low ≤ s.card.score c) ∧
    ∃ c, enumerated s c ∧ s.card.score c = s.card.low := by
  constructor
  · intro c hc
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (columns_checked s c hc)).2
  · exact ⟨_, witness_listed s, of_decide_eq_true (Bool.and_eq_true_iff.mp s.valid).2⟩

theorem table_bound {s : Step} {p : Point} {b : Int} (hp : p ∈ s.cells)
    (h : Realizes s.card p b (enumerated s)) : b ≤ s.card.nextCap :=
  step_bound columns_checked hp h

/-- The placement and the bare count b refer to one host. -/
theorem table_exclusion {p : Point} (hp : p ∈ points) {b : Int}
    (h : Supports enumerated p b) : False :=
  exclude_points columns_checked hp h

/-- Sufficient component bounds for the graph adapter. Counts here have
already been multiplied by the same denominator as the row sums. -/
theorem mass_bound {q vertices edges options clips : Int} {xs : List Nat}
    (split : (xs.length : Int) ≤ vertices + edges + options + clips)
    (hv : vertices ≤ 67*q) (he : edges ≤ 435*q) (ho : options ≤ 34*q)
    (hc : clips ≤ 2*34*13*13*q) : (xs.length : Int) ≤ mass*q := by
  unfold mass
  omega

/-- The two upstream steps are separate. First reach a Trial key, then
preserve the actual X bit through Trim. A graph proof must also supply
the starting bound, cleared incidences and mass at each reached cap. -/
theorem exclude_with_tables {G : Type} {eligible : G → Prop}
    (cell : G → Point) (bare : G → Int)
    (den : G → Step → Int) (cols : G → Step → List Nat)
    (trial : ∀ g, eligible g → ∃ r ∈ masks, r.atX (cell g).x = cell g)
    (trim : ∀ g, eligible g → ∀ r ∈ masks, r.atX (cell g).x = cell g →
      r.bits.testBit (cell g).x = true)
    (initial : ∀ g, eligible g → 0 ≤ bare g ∧ bare g ≤ (cell g).initial)
    (realize : ∀ g, eligible g → ∀ s ∈ route (cell g), bare g ≤ s.card.cap →
      Incidence s.card (cell g) (bare g) (den g s) (cols g s) (enumerated s))
    (size : ∀ g, eligible g → ∀ s ∈ route (cell g), bare g ≤ s.card.cap →
      ((cols g s).length : Int) ≤ mass * den g s) :
    ∀ g, ¬ eligible g := by
  apply exclude_of_coverage
    (cases := points) (realizes := fun g p => Supports enumerated p (bare g))
  · intro g hg
    obtain ⟨r, hr, he⟩ := trial g hg
    have hp := (point_iff (cell g)).mpr ⟨r, hr, he, trim g hg r hr he⟩
    refine ⟨cell g, hp, (initial g hg).1, (initial g hg).2, ?_⟩
    intro s hs hb
    exact ⟨den g s, cols g s, realize g hg s hs hb, size g hg s hs hb⟩
  · intro p hp g h
    exact table_exclusion hp h

end Erdos151.Order67.Prices34
