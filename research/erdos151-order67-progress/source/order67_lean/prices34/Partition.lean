import order67_lean.prices34.Trial
import order67_lean.prices34.Data
import order67_lean.certificates.Coverage

namespace Erdos151.Order67.Prices34
open Certificates

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem mask_size :
    masks.length = 210 ∧ (masks.filter (fun r => r.bits != 0)).length = 9 ∧
    points.length = 140 := by decide +kernel

theorem trial_keys_nodup : (masks.map (fun r => (r.e, r.c, r.d))).Nodup := by decide +kernel

theorem mask_exact : masks.flatMap Mask.expand = points := by decide +kernel

theorem points_nodup : points.Nodup := by decide +kernel

/-- No upper bound on the query X is required. -/
theorem point_iff (p : Point) :
    p ∈ points ↔ ∃ r ∈ masks, r.atX p.x = p ∧ r.bits.testBit p.x = true := by
  have sizes : masks.all (fun r => decide (r.bits < 2^128)) = true := by decide +kernel
  rw [← mask_exact, List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, (Mask.mem_expand (of_decide_eq_true (List.all_eq_true.mp sizes r hr)) p).mp h⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, (Mask.mem_expand (of_decide_eq_true (List.all_eq_true.mp sizes r hr)) p).mpr h⟩

inductive Step where
  | p01 | p02 | p03 | p04 | p05 | p06 | p07
  | p08 | p09 | p10 | p11 | p12 | p13 | p14
  deriving DecidableEq

def Step.card : Step → Card
  | .p01 => price01
  | .p02 => price02
  | .p03 => price03
  | .p04 => price04
  | .p05 => price05
  | .p06 => price06
  | .p07 => price07
  | .p08 => price08
  | .p09 => price09
  | .p10 => price10
  | .p11 => price11
  | .p12 => price12
  | .p13 => price13
  | .p14 => price14

structure Plan where
  key : Key
  steps : List Step

def plans : List Plan :=
  [⟨(18, 0, 1366), [.p01, .p02]⟩, ⟨(18, 0, 1370), [.p03]⟩,
   ⟨(18, 0, 1374), [.p04]⟩, ⟨(18, 0, 1378), [.p05, .p06]⟩,
   ⟨(18, 0, 1382), [.p07]⟩, ⟨(18, 0, 1386), [.p08]⟩,
   ⟨(18, 5, 0), [.p09]⟩, ⟨(20, 0, 1368), [.p10]⟩,
   ⟨(20, 0, 1372), [.p11]⟩, ⟨(20, 0, 1376), [.p12]⟩,
   ⟨(20, 0, 1380), [.p13]⟩, ⟨(22, 0, 0), [.p14]⟩]

def Plan.cells (g : Plan) : List Point := points.filter fun p => decide (p.key = g.key)
def selected (p : Point) : List Plan := plans.filter fun g => decide (p.key = g.key)
def route (p : Point) : List Step := (selected p).flatMap Plan.steps

theorem group_counts :
    plans.map (fun g => g.cells.length) = [38,8,8,6,4,1,13,33,6,5,3,15] ∧
    (plans.map Plan.key).Nodup := by decide +kernel

theorem unique_group (p : Point) (hp : p ∈ points) : (selected p).length = 1 := by
  have h : points.all (fun t => decide ((selected t).length = 1)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem price_counts :
    (plans.flatMap Plan.steps).Nodup ∧
    (plans.flatMap Plan.steps).length = 14 ∧
    (plans.flatMap Plan.steps).map (fun s =>
      (points.filter fun p => decide (s ∈ route p)).length) =
        [38,38,8,8,6,6,4,1,13,33,6,5,3,15] := by decide +kernel

theorem price_present (s : Step) : s ∈ plans.flatMap Plan.steps := by cases s <;> decide +kernel

theorem in_group {p : Point} {g : Plan} (hp : p ∈ points) (hg : g ∈ plans) :
    p ∈ g.cells ↔ g ∈ selected p := by simp [Plan.cells, selected, hp, hg]

end Erdos151.Order67.Prices34
