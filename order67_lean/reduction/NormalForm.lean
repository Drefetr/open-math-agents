import order67_lean.reduction.Presentation

/-! Compare NoSigning with the unrestricted functions used by
Order67NormalForm.exists_bare_maximal_counterexample_normal_form.
Positive values on bare edges and arbitrary values on nonedges are harmless. -/

namespace Erdos151.Order67.Reduction

open scoped Classical

variable {V : Type} {G : Graph V} {s : Sign V} {x y z : V}

def triangleHasColor (s : Sign V) (b : Bool) (x y z : V) : Prop :=
  s x y = some b ∨ s x z = some b ∨ s y z = some b

theorem has_iff (hs : SymmetricSign s) (b : Bool) :
    Has s b x y z ↔ triangleHasColor s b x y z := by
  unfold Has triangleHasColor
  rw [hs z x]
  exact or_congr Iff.rfl Or.comm

theorem mixed_iff (hs : SymmetricSign s) : Mixed (marked G) s ↔
    ∀ i j k, G.adj i j → G.adj i k → G.adj j k →
      (triangleHasColor s false i j k ↔ triangleHasColor s true i j k) := by
  constructor
  · intro m i j k ij ik jk
    rw [← has_iff hs,← has_iff hs]
    exact m i j k (tri_iff.mpr ⟨ij,ik,jk⟩).marked_tri
  · intro m i j k t
    obtain ⟨ij,ik,jk⟩ := tri_iff.mp (t.mono (marked_sub G))
    rw [has_iff hs,has_iff hs]
    exact m i j k ij ik jk

private noncomputable def onMarks (G : Graph V) (s : Sign V) : Sign V :=
  fun i j => if (marked G).adj i j then s i j else none

private theorem onMarks_admissible (hs : SymmetricSign s) (m : Mixed (marked G) s)
    (t : Tri G x y z) (neg : s x y = some false) : Admissible (marked G) (onMarks G s) := by
  have keep {i j} (e : (marked G).adj i j) : onMarks G s i j = s i j := if_pos e
  refine ⟨?_,?_,?_,x,y,false,(keep t.mark).trans neg⟩
  · intro i j
    unfold onMarks
    have iff : (marked G).adj i j ↔ (marked G).adj j i := ⟨(marked G).symm,(marked G).symm⟩
    rw [iff,hs i j]
  · intro i j b h
    by_cases e : (marked G).adj i j
    · exact e
    · simp [onMarks,e] at h
  · intro i j k u
    simp only [Has,keep u.1,keep u.2.1,keep u.2.2]
    exact m i j k u

/-- Exact triangle-touch formulation, with the sign convention of LinkTrimming. -/
theorem noSigning_iff : NoSigning G ↔
    ∀ s : Sign V, (∀ i j, s i j = s j i) →
      (∀ i j, Bare G i j → s i j ≠ some false) →
      (∀ i j k, G.adj i j → G.adj i k → G.adj j k →
        (triangleHasColor s false i j k ↔ triangleHasColor s true i j k)) →
      ¬ ∃ i j k, G.adj i j ∧ G.adj i k ∧ G.adj j k ∧ s i j = some false := by
  constructor
  · rintro h f hs _ mix ⟨i,j,k,ij,ik,jk,neg⟩
    exact h _ (onMarks_admissible hs ((mixed_iff hs).mpr mix)
      (tri_iff.mpr ⟨ij,ik,jk⟩) neg)
  · intro h f a
    obtain ⟨i,j,e,gone⟩ := a.trim_strict
    have neg : f i j = some false := Classical.byContradiction (fun no => gone ⟨e,no⟩)
    obtain ⟨k,ik,jk⟩ := common_iff.mp (a.support neg).2
    exact h f a.symm (fun _ _ b t => b.2 (a.support t).2) ((mixed_iff a.symm).mp a.mixed)
      ⟨i,j,k,e,ik,jk,neg⟩

end Erdos151.Order67.Reduction
