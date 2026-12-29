import Signed

/-! Restore an independent set of roots in ambient safety. A side lives on F,
so none of the hypotheses about H are applied outside its support. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration)
open Erdos151.RamseyRelative.Components (BothRows)

variable {α : Type} {d : Enumeration α} {G H : α → α → Prop}
  {D F X I : α → Prop} {C : Nat}

/-- The same X pays for every root. A link edge needs payment only if
the chosen side omits it. All marking witnesses live in G. -/
structure RootCover (G H : α → α → Prop) (D F X : α → Prop) : Prop where
  inside : Inside X F
  bare : ∀ r u, D r → F u → G r u → ¬ Marked G r u → X u
  link : ∀ r u v, D r → F u → F v → G r u → G r v → G u v →
    ¬ H u v → X u ∨ X v

/-- A triangle with no root is excluded by the side. At a root both
neighbours must be in I, where their edge would have to be retained. -/
theorem return_safe (g : Host G) (s : Side G H F) (roots : Independent G D)
    (cov : RootCover G H D F X) (sub : Inside I (fun z => F z ∧ ¬ X z))
    (ind : Independent H I) : Safe G (BothRows D I) := by
  have mem : Inside I F := fun z iz => (sub z iz).1
  have safe := side_safe s mem ind
  have other (r u : α) (dr : D r) (hu : BothRows D I u) (ru : G r u) : I u :=
    Or.elim hu (fun du => False.elim (roots r u dr du ru)) (fun iu => iu)
  have spoke (r u : α) (dr : D r) (iu : I u) (ru : G r u) : Marked G r u :=
    Classical.byContradiction (fun no => (sub u iu).2 (cov.bare r u dr (mem u iu) ru no))
  have triangle (r u v : α) (dr : D r) (hu : BothRows D I u) (hv : BothRows D I v)
      (ru : G r u) (uv : G u v) (vr : G v r) : False := by
    have iu := other r u dr hu ru
    have rv := g.symm v r vr
    have iv := other r v dr hv rv
    exact (cov.link r u v dr (mem u iu) (mem v iv) ru rv uv (ind u v iu iv)).elim
      (sub u iu).2 (sub v iv).2
  constructor
  · intro u v hu hv uv
    rcases hu with du | iu
    · exact spoke u v du (other u v du hv uv) uv
    rcases hv with dv | iv
    · obtain ⟨w, vw, uw⟩ := (spoke v u dv iu (g.symm u v uv)).2
      exact ⟨uv, w, uw, vw⟩
    exact safe.1 u v iu iv uv
  · intro u v w hu hv hw uv vw wu
    rcases hu with du | iu
    · exact triangle u v w du hv hw uv vw wu
    rcases hv with dv | iv
    · exact triangle v w u dv hw (.inr iu) vw wu uv
    rcases hw with dw | iw
    · exact triangle w u v dw (.inr iu) (.inr iv) wu uv vw
    exact safe.2 u v w iu iv iw uv vw wu

theorem return_cap (g : Host G) (s : Side G H F)
    (cap : ∀ U, Safe G U → d.card U ≤ C)
    (roots : Independent G D) (sep : Apart D F) (cov : RootCover G H D F X) :
    Capped H d.card (C - d.card D) (fun z => F z ∧ ¬ X z) := by
  intro I sub ind
  have disj : Apart D I := fun x dx ix => sep x dx (sub x ix).1
  have bound := cap _ (return_safe g s roots cov sub ind)
  rw [card_union d disj] at bound
  omega

/-- Keep the order identity additive, even when the support is empty. -/
theorem return_restriction (g : Host G) (s : Side G H F)
    (cap : ∀ U, Safe G U → d.card U ≤ C)
    (roots : Independent G D) (part : ∀ z, F z ↔ ¬ D z) (cov : RootCover G H D F X) :
    Realized (C - d.card D) (d.card (fun z => F z ∧ ¬ X z)) ∧
    d.card allV = d.card D + (d.card X + d.card (fun z => F z ∧ ¬ X z)) := by
  let T := fun z => F z ∧ ¬ X z
  have sep : Apart D F := fun z dz fz => (part z).mp fz dz
  have rest : Inside T F := fun _ tz => tz.1
  refine ⟨side_realized g s rest (return_cap g s cap roots sep cov), ?_⟩
  have full : d.card D + d.card F = d.card allV := by
    rw [show F = (fun z => ¬ D z) from funext fun z => propext (part z)]
    exact card_comp d D
  have splitF : F = BothRows X T := by
    funext z
    apply propext
    constructor
    · intro fz
      by_cases xz : X z
      · exact .inl xz
      · exact .inr ⟨fz, xz⟩
    · exact fun h => Or.elim h (cov.inside z) (rest z)
  have disj : Apart X T := fun _ xz tz => tz.2 xz
  rw [splitF, card_union d disj] at full
  exact full.symm

/-- For three roots the net allowance for X is thirteen less three. -/
theorem return_three_bound_of_gap (gap : ∀ q : Nat, 3 ≤ q → M q + 13 ≤ M (q+3))
    (g : Host G) (s : Side G H F) (cap : ∀ U, Safe G U → d.card U ≤ C) (hC : 6 ≤ C)
    (roots : Independent G D) (size : d.card D = 3)
    (part : ∀ z, F z ↔ ¬ D z) (cov : RootCover G H D F X) :
    d.card allV + 10 ≤ M C + d.card X := by
  obtain ⟨old, count⟩ := return_restriction g s cap roots part cov
  rw [size] at old
  have upper := realized_iff.mp old
  have jump := gap (C-3) (by omega)
  rw [show C-3+3 = C by omega] at jump
  omega

/-- A full-order comparison. No relation to the reconstructed graph's
labels or edges is imposed beyond the order and its Good witness. -/
theorem return_three_of_gap (gap : ∀ q : Nat, 3 ≤ q → M q + 13 ≤ M (q+3))
    (g : Host G) (s : Side G H F) (cap : ∀ U, Safe G U → d.card U ≤ C) (hC : 6 ≤ C)
    (roots : Independent G D) (size : d.card D = 3)
    (part : ∀ z, F z ↔ ¬ D z) (cov : RootCover G H D F X) (cost : d.card X ≤ 10) :
    Realized C (d.card allV) := by
  have bound := return_three_bound_of_gap gap g s cap hC roots size part cov
  exact realized_iff.mpr (by omega)

/-- At cost eleven and order one above the maximum, the actual
restricted side attains the smaller maximum and the jump is exact. -/
theorem return_eleven_of_gap (gap : ∀ q : Nat, 3 ≤ q → M q + 13 ≤ M (q+3))
    (g : Host G) (s : Side G H F) (cap : ∀ U, Safe G U → d.card U ≤ C) (hC : 6 ≤ C)
    (roots : Independent G D) (size : d.card D = 3)
    (part : ∀ z, F z ↔ ¬ D z) (cov : RootCover G H D F X)
    (cost : d.card X = 11) (order : d.card allV = M C + 1) :
    M C = M (C-3) + 13 ∧ d.card (fun z => F z ∧ ¬ X z) = M (C-3) := by
  obtain ⟨old, count⟩ := return_restriction g s cap roots part cov
  rw [size] at old
  have upper := realized_iff.mp old
  have jump := gap (C-3) (by omega)
  rw [show C-3+3 = C by omega] at jump
  constructor <;> omega

end Erdos151.RamseyRelative.Gap
