import Refinement20
import Profiles21

/-! A single extra price coordinate from the pointwise terminal budget.
    The same integer threshold detects all eight archived dual profiles. -/
namespace Erdos151.Adaptive.Trial
open Finset Erdos151.GeneralLower.PaidDeletion.DirectBand

def gap (r d : ℤ) := max 0 (r-d)

theorem Ready.cut {n s k : ℕ} {t : Trial n} (h : t.Ready s k) (r : ℤ) :
    (∑ x, if (t.row x).live then 0 else gap (2*r) (t.row x).width) ≤
    ∑ x, if (t.row x).live then 0 else
      gap r (t.degree false x) + gap r (t.degree true x) := by
  apply sum_le_sum
  intro x _
  cases hx : (t.row x).live
  · have := h.budget x hx
    simp only [Bool.false_eq_true,if_false,gap]
    omega
  · simp

/-- Difference of the two sides after grouping the inactive vertices
    and their comparison degrees. Each d0 entry represents one side. -/
def charge (r : ℤ) (idle degree : Bool) (x : CutRow) (d : ℕ) : ℤ :=
  (if idle then gap (2*r) x.width else 0) - (if degree then gap r d else 0)

#print axioms Ready.cut
end Erdos151.Adaptive.Trial

namespace Erdos151.Cap20.Limit
open Erdos151.Adaptive.Trial Role
def violation (L : Profile) : ℤ :=
  ws L fun y => charge 16 (decide (y.role = idle)) (decide (y.role = d0)) y.x y.d

theorem violations20 :
    violation profile160 = 26 ∧ violation profile161 = 44642 ∧
    violation integral160 = 36 ∧ violation integral161 = 48 := by decide +kernel

#print axioms violations20
end Erdos151.Cap20.Limit

namespace Erdos151.Cap21.Limit
open Erdos151.Adaptive.Trial Role
def violation (L : Profile) : ℤ :=
  ws L fun y => charge 16 (decide (y.role = idle)) (decide (y.role = d0)) y.x y.d

theorem violations21 :
    violation profile173 = 29693 ∧ violation profile174 = 25519 ∧
    violation profile175 = 16211 ∧ violation profile176 = 22880 ∧
    violation profile177 = 23788 ∧ violation profile178 = 1642673 := by decide +kernel

#print axioms violations21
end Erdos151.Cap21.Limit
