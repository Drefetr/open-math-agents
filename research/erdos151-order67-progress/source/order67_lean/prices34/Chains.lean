import order67_lean.prices34.Partition
import order67_lean.prices34.Bound

namespace Erdos151.Order67.Prices34
open Certificates

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem Step.valid (s : Step) : s.card.test = true := by cases s <;> decide +kernel

def Step.cells (s : Step) := points.filter (fun p => decide (s ∈ route p))

theorem Step.mem_cells {s : Step} {p : Point} :
    p ∈ s.cells ↔ p ∈ points ∧ s ∈ route p := by simp [Step.cells]

def Step.exact (s : Step) : Bool :=
  s.cells.all s.card.atPoint &&
  s.cells.any (fun p => decide (p.width = s.card.wCap)) &&
  s.cells.any (fun p => decide (p.v = s.card.vCap)) &&
  s.cells.any (fun p => decide (s.card.raw p = s.card.rawMax))

theorem Step.checked (s : Step) : s.exact = true := by cases s <;> decide +kernel

/-- Each maximum is attained, possibly at different cells. -/
theorem maxima (s : Step) :
    (∀ p ∈ s.cells, p.width ≤ s.card.wCap ∧ p.v ≤ s.card.vCap ∧
                      s.card.raw p ≤ s.card.rawMax) ∧
    (∃ p ∈ s.cells, p.width = s.card.wCap) ∧
    (∃ p ∈ s.cells, p.v = s.card.vCap) ∧
    (∃ p ∈ s.cells, s.card.raw p = s.card.rawMax) := by
  have h := s.checked
  simp only [Step.exact, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Card.atPoint, decide_eq_true_eq] at h
  exact ⟨fun p hp => (h.1.1.1 p hp).2.2, h.1.1.2, h.1.2, h.2⟩

def chain : Int → List Step → Bool
  | k, [] => decide (k < 0)
  | k, s :: ss => decide (k = s.card.cap) && chain s.card.nextCap ss

theorem all_chains : points.all (fun p => chain p.initial (route p)) = true := by
  decide +kernel

/-- A common b is required throughout. At each reached cap a new cleared
incidence table may be supplied, including a different denominator. -/
def Supports (allowed : Step → Nat → Prop) (p : Point) (b : Int) : Prop :=
  0 ≤ b ∧ b ≤ p.initial ∧
    ∀ s ∈ route p, b ≤ s.card.cap → Realizes s.card p b (allowed s)

theorem Step.at_cell {s : Step} {p : Point} (hp : p ∈ s.cells) :
    s.card.atPoint p = true := by
  have ok := s.checked
  simp only [Step.exact, Bool.and_eq_true] at ok
  exact List.all_eq_true.mp ok.1.1.1 p hp

theorem step_bound {allowed : Step → Nat → Prop}
    (cols : ∀ s c, allowed s c → s.card.good c = true)
    {p : Point} {b : Int} {s : Step} (hp : p ∈ s.cells)
    (h : Realizes s.card p b (allowed s)) : b ≤ s.card.nextCap :=
  bound s.valid (Step.at_cell hp) (cols s) h

theorem chain_sound {allowed : Step → Nat → Prop}
    (cols : ∀ s c, allowed s c → s.card.good c = true)
    {p : Point} {b k : Int} {ss : List Step}
    (ok : chain k ss = true) (hb : b ≤ k)
    (mem : ∀ s ∈ ss, p ∈ s.cells)
    (h : ∀ s ∈ ss, b ≤ s.card.cap → Realizes s.card p b (allowed s)) : b < 0 := by
  induction ss generalizing k with
  | nil =>
    simp [chain] at ok
    omega
  | cons s ss ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hs : s ∈ s :: ss := List.mem_cons_self
    have first := h s hs (by rw [← ok.1]; exact hb)
    exact ih ok.2 (step_bound cols (mem s hs) first)
      (fun t ht => mem t (List.mem_cons_of_mem _ ht))
      (fun t ht => h t (List.mem_cons_of_mem _ ht))

theorem exclude_points {allowed : Step → Nat → Prop}
    (cols : ∀ s c, allowed s c → s.card.good c = true)
    {p : Point} (hp : p ∈ points) {b : Int} (h : Supports allowed p b) : False :=
  Int.not_lt_of_ge h.1 (chain_sound cols (List.all_eq_true.mp all_chains p hp) h.2.1
    (fun _ hs => Step.mem_cells.mpr ⟨hp, hs⟩) h.2.2)

end Erdos151.Order67.Prices34
