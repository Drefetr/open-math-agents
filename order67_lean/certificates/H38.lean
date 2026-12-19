import order67_lean.certificates.Mixed
import order67_lean.certificates.Coverage

namespace Erdos151.Order67.Certificates.H38

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

inductive Step where
  | first | second | third | mixed | top

def Step.card : Step → Card
  | .first => pure14
  | .second => pure6
  | .third => pure2
  | .mixed => mixed22
  | .top => pure30

theorem Step.valid (s : Step) : s.card.test = true := by
  cases s with
  | mixed => exact mixed_test
  | _ => decide +kernel

def route (p : Point) : List Step :=
  if p.m = 1 then [.mixed] else if p.e = 30 then [.top] else [.first, .second, .third]

def chain (p : Point) : Int → List Step → Bool
  | k, [] => decide (k < 0)
  | k, s :: ss =>
    decide (k = s.card.cap) && s.card.atPoint p && chain p s.card.nextCap ss

theorem all_chains :
    points.all (fun p => chain p (14+8*p.m) (route p)) = true := by decide +kernel

/-- The supplied graph interpretation must be valid at each cap we reach.
The incidence table and interpolation denominator may vary with the price. -/
def Supports (allowed : Step → Nat → Prop) (p : Point) (b : Int) : Prop :=
  0 ≤ b ∧ b ≤ 14+8*p.m ∧
    ∀ s ∈ route p, b ≤ s.card.cap → Realizes s.card p b (allowed s)

theorem chain_sound {allowed : Step → Nat → Prop}
    (cols : ∀ s c, allowed s c → s.card.good c = true)
    {p : Point} {b k : Int} {ss : List Step}
    (ok : chain p k ss = true) (hb : b ≤ k)
    (h : ∀ s ∈ ss, b ≤ s.card.cap → Realizes s.card p b (allowed s)) : b < 0 := by
  induction ss generalizing k with
  | nil =>
    simp [chain] at ok
    omega
  | cons s ss ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    have first := h s (List.mem_cons_self ..) (by rw [← ok.1.1]; exact hb)
    exact ih ok.2 (bound s.valid ok.1.2 (cols s) first)
      (fun t ht => h t (List.mem_cons_of_mem _ ht))

theorem exclude_points {allowed : Step → Nat → Prop}
    (cols : ∀ s c, allowed s c → s.card.good c = true)
    {p : Point} (hp : p ∈ points) {b : Int} (h : Supports allowed p b) : False :=
  Int.not_lt_of_ge h.1 (chain_sound cols (List.all_eq_true.mp all_chains p hp) h.2.1 h.2.2)

/-- A live key retains all six source fields and a single set bit. -/
def live : List (Record × Nat) :=
  records.flatMap fun r =>
    ((List.range 128).filter r.mask.testBit).map fun x => (r,x)

theorem live_iff (r : Record) (x : Nat) :
    (r,x) ∈ live ↔ r ∈ records ∧ r.mask.testBit x = true := by
  have sizes : records.all (fun a => decide (a.mask < 2^128)) = true := by decide +kernel
  constructor
  · intro h
    obtain ⟨r', hr, hx⟩ := List.mem_flatMap.mp h
    obtain ⟨x', hmem, e⟩ := List.mem_map.mp hx
    cases e
    exact ⟨hr, (List.mem_filter.mp hmem).2⟩
  · rintro ⟨hr, hx⟩
    have hlt : r.mask < 2^128 := of_decide_eq_true (List.all_eq_true.mp sizes r hr)
    have small : x < 128 := by
      apply Nat.lt_of_not_ge
      intro h
      have hf := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt
        (Nat.pow_le_pow_right (by decide) h))
      simp [hx] at hf
    exact List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr
      ⟨x, List.mem_filter.mpr ⟨List.mem_range.mpr small, hx⟩, rfl⟩⟩

def joinKey (k : Record × Nat) (p : Point) : Bool :=
  decide (k.1.e = p.e ∧ k.1.d = p.d ∧ k.2 = p.x)

theorem table_size :
    records.length = 9 ∧ live.length = 83 ∧ points.length = 65 := by decide +kernel

theorem table_coverage : covers live points joinKey = true := by decide +kernel

theorem point_for_bit {r : Record} {x : Nat} (hr : r ∈ records)
    (hx : r.mask.testBit x = true) : ∃ p ∈ points, joinKey (r,x) p = true :=
  covers_sound table_coverage ((live_iff r x).mpr ⟨hr,hx⟩)

/-- Coverage of the published projection does not prove that a graph occurs in it.
In particular the graph bridge must supply an actual placement and its incidences. -/
theorem exclude_of_bridge {G : Type} {eligible : G → Prop} {allowed : Step → Nat → Prop}
    (cols : ∀ s c, allowed s c → s.card.good c = true)
    (bridge : ∀ g, eligible g → ∃ p ∈ points, ∃ b, Supports allowed p b) :
    ∀ g, ¬ eligible g := by
  apply exclude_of_coverage (realizes := fun _ p => ∃ b, Supports allowed p b) bridge
  rintro p hp _ ⟨b, h⟩
  exact exclude_points cols hp h

end Erdos151.Order67.Certificates.H38
