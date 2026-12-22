import order67_lean.master.Omit
import order67_lean.master.PureCut

/-! Apply the simultaneous omission theorem separately after deleting
the closed neighbourhood of each pure high touching the active set. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33 LiveDeletion
variable {G : Host} {x : V}

def OmissionRows (G : Host) : Prop :=
  ∀ x, high G x → 0 < Selection.r G x →
    ∀ l, l ≤ edges (inherited G (highExterior G x)) - triangles (inherited G (highExterior G x)) →
      4 * (ComparisonFloors.val Selection32.reduced12 (66-degree G x) : Int) +
        2 * omitGain l + 2 * neighbours G (fun v => (degree G v : Int) + Reduction.bareDegree G v) x
        ≤ Selection.width G

theorem opened (span : ∀ Q, Witness G Q → order Q = supportSize G)
    (hit : 0 < Selection.r G x) : Colourable (inherited G (highExterior G x)) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  have z : Selection.r G x = 0 := by
    apply count_empty
    intro v e
    have lt := count_lt (S := support Q) (T := active G)
      (fun _ h => WitnessCore.support_sub_active w h) e.1
      (fun a => (s v a).2.2 e.2.1)
    exact (Nat.ne_of_lt lt) (span Q w)
  omega

theorem omission_rows (k : K4Free G) (cap : Cap G)
    (pure : ∀ v, ¬ active G v → degree G v = Reduction.bareDegree G v)
    (span : ∀ Q, Witness G Q → order Q = supportSize G)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) : OmissionRows G := by
  intro x hx hit l bound
  obtain ⟨c,g⟩ := opened span hit
  obtain ⟨D,h,saved⟩ := simultaneous_omit_marked k g bound
  have side (i : Bool) := Selection32.validReduced12 nine ten (count (highExterior G x))
    _ (Trim.ok h i).triangleFree _ (high_comparison cap (fun _ a => a) (Trim.ok h i)) rfl
  have a := side true
  have b := side false
  have mass := Trim.side_mass h
  have eq : count (highExterior G x) = 66-degree G x := by
    have := high_exterior_size G x
    omega
  have z : degree (marked G) x = 0 := by
    have := pure x (fun ac => Nat.not_lt_of_ge (WitnessCore.active_low k cap ac) hx)
    have := degree_split G x
    omega
  have zero : Exterior41.mass (marked G) (G.adj x) (G.adj x) = 0 := by
    rw [← total_zero]
    apply total_congr
    intro v
    by_cases e : G.adj x v
    · have u : into (marked G) (G.adj x) v = 0 := by
        apply count_empty
        intro y t
        have m : (marked G).adj x v := ⟨e,y,G.symm t.1,G.symm t.2.1⟩
        have := WitnessCore.support_iff_degree_pos.mp (show support (marked G) x from ⟨v,m⟩)
        omega
      simp [keep,u]
    simp [keep,e]
  have total := high_width G x
  rw [zero] at total
  unfold residual at total
  rw [← eq]
  omega

end Erdos151.Order67.Master
