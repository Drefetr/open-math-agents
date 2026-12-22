import order67_lean.master.Span36
import order67_lean.master.Geometry36
import order67_lean.master.SlopeBill36

/-! The allowed number of missing witness vertices controls which high
roots support both types of comparison without an omission payment. -/
namespace Erdos151.Order67.Master.Spend36
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host} {hit miss : Nat}

theorem short36 (f : Facts G) (p : Exterior G)
    (fl : WitnessCore.OrderFloor G 28)
    (l : exc (J G) ≤ 26 ∨ 2 ≤ miss) (m : exc (J G) ≤ 32 ∨ 3 ≤ miss)
    (n : exc (J G) ≤ 34 ∨ 4 ≤ miss) (pos : 0 < miss) :
    ∀ Q, Witness G Q → supportSize G + 1 ≤ order Q + miss := by
  intro Q w
  have lo : 28 ≤ order Q := fl Q w
  have up : order Q ≤ supportSize G := WitnessCore.order_le_supportSize w
  have size := p.size
  have level := f.individual Q w
  have bound := omitted36 f p w
  have even := LowerDensity.even_exc Q
  have level' : 29 ≤ order Q → 20 ≤ exc Q := by
    intro q
    by_contra no
    have := f.rank Q w (by omega) (by omega) (by omega)
    omega
  have options : order Q = 28 ∨ order Q = 29 ∨ order Q = 30 ∨ order Q = 31 := by omega
  rcases options with h|h|h|h <;> rw [h] at bound <;> omega

theorem plain (l : Lower) (f : Facts G) (done : Complete G) (p : Exterior G)
    (can : ∀ x, high G x → hit ≤ Selection.r G x → Colourable (inherited G (highExterior G x))) :
    Sloped.PlainBound G hit := by
  intro x hx met u v a b uv nv ok ok'
  obtain ⟨c,proper⟩ := can x hx met
  have := retained_slope l f done p hx (t := 0) (Trim.untrimmed proper) (by omega) u v a b uv nv ok ok'
  rw [Int.mul_zero] at this
  omega

end Erdos151.Order67.Master.Spend36
