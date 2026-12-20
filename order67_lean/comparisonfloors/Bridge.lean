import order67_lean.comparisonfloors.Terminal

/-! Deletion, selection and high-root consumers on the original labels. -/
namespace Erdos151.Order67.ComparisonFloors
open Reduction Exterior41 Weighted27.Ramsey

variable {G F : Host} {P : Set67} {c : Paint}

theorem ordinary66 (h : Nine) (g : Ten) (cap : Cap G)
    (good : Good (inherited G P) c) (size : count P = 66) :
    let K := comparison G P c good
    37224 + bill K P theta + 6*(count (fun x => P x ∧ into K P x = 13) : Int) ≤
      116 * edges (cut K P) :=
  selection h g cap (comparison_ok good) size

theorem anchored (cap : Cap G) (ok : ComparisonOK G P F) {x : V}
    (outside : ∀ y, P y → y ≠ x ∧ ¬ G.adj x y) : Bound F P 12 := by
  intro S sub ind
  have safe : Safe G (fun i => i = x) := by
    constructor
    · rintro _ rfl _ rfl _ _ t
      exact G.loopless _ t.1
    · rintro _ rfl _ rfl e
      exact G.loopless _ e.1
  have h := private_independence cap ok safe
    (by rintro i rfl p; exact (outside _ p).1 rfl) sub ind
    (by rintro i j rfl sj a; exact ((outside _ (sub j sj)).2 a).elim)
    (by rintro i j _ rfl rfl _ _ _; rfl)
    (by rintro i rfl j _ a _; exact ((outside _ (sub j a.1)).2 a.2).elim)
  rw [count_singleton] at h
  omega

theorem allHigh {n b : Nat} (fl : Floor 12 n b) (cap : Cap G) (ok : ComparisonOK G P F)
    {x : V} (outside : ∀ y, P y → y ≠ x ∧ ¬ G.adj x y) (size : count P = n) :
    4 * (b : Int) ≤ 4 * edges (cut F P) := by
  have lo := fl F ok.triangleFree P (anchored cap ok outside) size
  rw [mass_edges] at lo
  omega

theorem high53 (h : Nine) (g : Ten) (cap : Cap G) (good : Good (inherited G P) c)
    {x : V} (outside : ∀ y, P y → y ≠ x ∧ ¬ G.adj x y) (size : count P = 53) :
    804 ≤ 4 * edges (cut (comparison G P c good) P) :=
  allHigh (b := 201) (validStrong12 h g 53) cap (comparison_ok good) outside size

def smallFee : Nat → Int
  | 11 => 3
  | 12 => 7
  | 13 => 14
  | _ => 0

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- The supplementary three comparisons used for the low-excess mode at
26 and 27 highs. Use the degree in the comparison before bounding bare fees. -/
theorem smallThree (h : Nine) (g : Elementary) (cap : Cap G) (ok : ComparisonOK G P F) :
    (count P = 66 → 16698 + bill F P smallFee ≤ 26 * mass F P P) ∧
    (count P = 65 → 15973 + bill F P smallFee ≤ 26 * mass F P P) ∧
    (count P = 64 → 15308 + bill F P smallFee ≤ 26 * mass F P P) := by
  refine ⟨?_,?_,?_⟩
  · intro sz
    have p : price 12 66 weak12 smallFee 26 1 2 506 = true := by decide +kernel
    have := weighted (validWeak12 h g) ok.triangleFree (fromComparison cap ok) sz (by decide : (0:Int) ≤ 1) p
    omega
  · intro sz
    have p : price 12 65 weak12 smallFee 26 49 96 23591 = true := by decide +kernel
    have := weighted (validWeak12 h g) ok.triangleFree (fromComparison cap ok) sz (by decide : (0:Int) ≤ 49) p
    omega
  · intro sz
    have p : price 12 64 weak12 smallFee 26 13 25 5980 = true := by decide +kernel
    have := weighted (validWeak12 h g) ok.triangleFree (fromComparison cap ok) sz (by decide : (0:Int) ≤ 13) p
    omega

end Erdos151.Order67.ComparisonFloors
