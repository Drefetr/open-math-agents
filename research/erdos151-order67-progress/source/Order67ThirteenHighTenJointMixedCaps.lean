import Order67ThirteenHighTenJointProbe

/-! A retained mixed extra must fit a genuine impure grade at its own label. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H J F : Finset (Fin 67)} {x : Fin 67}

noncomputable def impureEligibleExtras (G : SimpleGraph (Fin 67)) (H J : Finset (Fin 67))
    (x : Fin 67) (floor ceiling : Fin 67 → ℕ) (degreeCap : Fin 67 → ℕ → ℕ) : Finset (Fin 67) :=
  (eligibleHighExtras G H J x).filter (fun y => ∃ b ∈ Icc (floor y) (ceiling y), b + 2 ≤ degreeCap y b)

theorem retained_extras_fit_impure_caps {floor ceiling : Fin 67 → ℕ} {degreeCap : Fin 67 → ℕ → ℕ}
    (hF : F ⊆ eligibleHighExtras G H J x)
    (hImp : ∀ y ∈ F, ¬ PureAt G y ∧ bareDegree G y + 2 ≤ G.degree y)
    (hGrade : ∀ y ∈ J ∩ H, floor y ≤ bareDegree G y ∧ bareDegree G y ≤ ceiling y)
    (hDegree : ∀ y ∈ J ∩ H, G.degree y - purity G y ≤ degreeCap y (bareDegree G y)) :
    F ⊆ impureEligibleExtras G H J x floor ceiling degreeCap := by
  intro y hy
  have hElig := hF hy
  have hIn := (mem_filter.mp hElig).1
  have hB := mem_Icc.mpr (hGrade y hIn)
  obtain ⟨hN,hD⟩ := hImp y hy
  have hD' := hDegree y hIn
  simp [purity,hN] at hD'
  exact mem_filter.mpr ⟨hElig,⟨bareDegree G y,hB,hD.trans hD'⟩⟩

theorem raw_upper_with_impure_extras {ceiling impureCeiling : Fin 67 → ℕ}
    (hF : F ⊆ J ∩ H) (hAll : ∀ y ∈ J ∩ H, bareDegree G y ≤ ceiling y)
    (hMixed : ∀ y ∈ F, bareDegree G y ≤ impureCeiling y) :
    gradeBonus G H J ≤ (∑ y ∈ (J ∩ H) \ F, (ceiling y - 5)) +
      ∑ y ∈ F, (impureCeiling y - 5) := by
  unfold gradeBonus
  rw [← sum_sdiff (f := fun y => bareDegree G y - 5) hF]
  exact add_le_add (sum_le_sum (fun y hy => Nat.sub_le_sub_right (hAll y (mem_sdiff.mp hy).1) 5))
    (sum_le_sum (fun y hy => Nat.sub_le_sub_right (hMixed y hy) 5))

#print axioms retained_extras_fit_impure_caps
#print axioms raw_upper_with_impure_extras

/-- Largest grade compatible with an ordinary nonbare edge. -/
def impureGradeCeiling (lo hi : ℕ) (degreeCap : ℕ → ℕ) : ℕ :=
  ((Icc lo hi).filter (fun b => b + 2 ≤ degreeCap b)).sup id

theorem raw_upper_with_retained_impure_grades {floor ceiling : Fin 67 → ℕ}
    {degreeCap : Fin 67 → ℕ → ℕ}
    (hF : F ⊆ J ∩ H)
    (hGrades : ∀ y ∈ J ∩ H, floor y ≤ bareDegree G y ∧ bareDegree G y ≤ ceiling y)
    (hDegree : ∀ y ∈ J ∩ H, G.degree y - purity G y ≤ degreeCap y (bareDegree G y))
    (hImp : ∀ y ∈ F, ¬ PureAt G y ∧ bareDegree G y + 2 ≤ G.degree y) :
    gradeBonus G H J ≤ (∑ y ∈ (J ∩ H) \ F, (ceiling y - 5)) +
      ∑ y ∈ F, (impureGradeCeiling (floor y) (ceiling y) (degreeCap y) - 5) := by
  apply raw_upper_with_impure_extras hF (fun y hy => (hGrades y hy).2)
  intro y hy
  obtain ⟨hNotPure,hExtra⟩ := hImp y hy
  have hD := hDegree y (hF hy)
  rw [purity,if_neg hNotPure,Nat.sub_zero] at hD
  apply le_sup (f := id)
  exact mem_filter.mpr ⟨mem_Icc.mpr (hGrades y (hF hy)),hExtra.trans hD⟩

#print axioms raw_upper_with_retained_impure_grades

/-- The same grade supplies both terms of the weighted high-anchor score. -/
def anchorScore (grades : Finset ℕ) (contactCap : ℕ → ℕ) (w : ℕ) : ℕ :=
  grades.sup (fun b => w * (b - 5) + contactCap b)

theorem anchor_score_of_actual_grade {grades : Finset ℕ} {contactCap : ℕ → ℕ}
    {w grade contacts p : ℕ} (hb : grade ∈ grades) (hContact : contacts - p ≤ contactCap grade) :
    w * (grade - 5) + contacts ≤ anchorScore grades contactCap w + p := by
  have hScore : w * (grade - 5) + contactCap grade ≤ anchorScore grades contactCap w :=
    le_sup (f := fun b => w * (b - 5) + contactCap b) hb
  omega

#print axioms anchor_score_of_actual_grade
end Erdos151.Order67.RankTenJoint
