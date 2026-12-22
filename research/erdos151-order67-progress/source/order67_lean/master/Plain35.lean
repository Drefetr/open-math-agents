import order67_lean.master.Span35
import order67_lean.master.Geometry35
import order67_lean.master.SlopeBill35

/-! The allowed number of missing witness vertices controls which high
roots support both types of comparison without an omission payment. -/
namespace Erdos151.Order67.Master.Spend35
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host} {hit miss : Nat}

theorem short35 (f : Facts G) (p : Exterior G)
    (l : exc (J G) ≤ 26 ∨ 2 ≤ miss) (m : exc (J G) ≤ 32 ∨ 3 ≤ miss)
    (n : exc (J G) ≤ 36 ∨ 6 ≤ miss) (pos : 0 < miss) :
    ∀ Q, Witness G Q → supportSize G + 1 ≤ order Q + miss := by
  intro Q w
  have lo : 27 ≤ order Q := f.floor Q w
  have up : order Q ≤ supportSize G := WitnessCore.order_le_supportSize w
  have size := p.size
  have level := f.individual Q w
  by_cases hi : exc (J G) ≤ 26
  · have := span26 f p hi Q w
    omega
  have bound := omitted35 f p w
  dsimp at bound
  by_cases sm : exc Q ≤ 18
  · by_cases big : order Q = 32
    · omega
    have := f.rank Q w (by omega) (by omega) sm
    have options : order Q = 27 ∨ order Q = 28 := by omega
    rcases options with h|h <;> rw [h] at bound <;> omega
  have even := LowerDensity.even_exc Q
  have options : order Q = 27 ∨ order Q = 28 ∨ order Q = 29 ∨
      order Q = 30 ∨ order Q = 31 ∨ order Q = 32 := by omega
  rcases options with h|h|h|h|h|h <;> rw [h] at bound <;> omega

theorem can35 (_f : Facts G)
    (span : ∀ Q, Witness G Q → supportSize G + 1 ≤ order Q + hit) :
    ∀ x, high G x → hit ≤ Selection.r G x → Colourable (inherited G (highExterior G x)) := by
  intro x _ n
  apply Classical.byContradiction
  intro bad
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  have count : order Q + Selection.r G x ≤ supportSize G :=
    count_disjoint_le (fun _ h => WitnessCore.support_sub_active w h) (fun _ h => h.1)
      (fun v h t => (s v h).2.2 t.2.1)
  have := span Q w
  omega

theorem plain (l : Lower) (f : Facts G) (done : Complete G) (p : Exterior G)
    (can : ∀ x, high G x → hit ≤ Selection.r G x → Colourable (inherited G (highExterior G x))) :
    Sloped.PlainBound G hit := by
  intro x hx met u v a b uv nv ok ok'
  obtain ⟨c,proper⟩ := can x hx met
  have := retained_slope l f done p hx (t := 0) (Trim.untrimmed proper) (by omega) u v a b uv nv ok ok'
  rw [Int.mul_zero] at this
  omega

end Erdos151.Order67.Master.Spend35
