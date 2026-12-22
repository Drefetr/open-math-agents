import order67_lean.master.Conflict37
import order67_lean.pathrank.Rank

/-! The bare pairs touching the anchor set cannot also be conflicts
between outsiders. Charge both orientations of each such pair. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices
open scoped Classical
open private Pure.indep_bare from order67_lean.lowerprices.Pure
variable {G : Host} {x : V}

def anchor (G : Host) (x : V) : Set67 :=
  fun y => Reduction.Bare G x y ∧ ¬ high G y

def lows (G : Host) : Set67 := fun y => ¬ high G y

noncomputable def internal (G : Host) (y : V) : Int :=
  (Reduction.bareDegree G y : Int) - highBare G y

theorem internal_eq (G : Host) (y : V) :
    internal G y = (into (Selection.bareNet G) (lows G) y : Int) := by
  unfold internal Reduction.bareDegree highBare into
  rw [← indicator,← indicator,← indicator,← total_sub]
  apply total_congr
  intro z
  by_cases h : high G z <;> by_cases b : Reduction.Bare G y z <;>
    simp [keep,Selection.bareNet,lows,high] at h ⊢ <;> simp [h,b]

theorem B_eq (G : Host) : B G = mass (Selection.bareNet G) (lows G) (lows G) := by
  change Exterior41.total (fun v => keep (lows G v) (internal G v)) = _
  simp only [internal_eq,mass]

theorem bare_capacity (G : Host) (x : V) :
    mass (Selection.bareNet G) (low G x) (low G x) +
      2 * Exterior41.total (fun y => keep (anchor G x y) (internal G y)) ≤ B G := by
  have eq : Exterior41.total (fun y => keep (anchor G x y) (internal G y)) =
      mass (Selection.bareNet G) (anchor G x) (lows G) := by simp only [internal_eq,mass]
  rw [eq,B_eq,two_mul]
  conv_lhs =>
    arg 2
    arg 2
    rw [mass_symm]
  simp only [mass,into,← indicator,take_out,← total_add]
  refine total_le fun u => total_le fun v => ?_
  have lu : low G x u → lows G u := fun a => a.2
  have lv : low G x v → lows G v := fun a => a.2
  have au : anchor G x u → lows G u := fun a => a.2
  have av : anchor G x v → lows G v := fun a => a.2
  have du : low G x u → ¬ anchor G x u := fun a b => a.1.2 b.1.1
  have dv : low G x v → ¬ anchor G x v := fun a b => a.1.2 b.1.1
  by_cases edge : (Selection.bareNet G).adj u v
  · have no : anchor G x u → ¬ anchor G x v := fun a b =>
      Pure.indep_bare G x _ _ a.1 b.1 edge.1
    by_cases a : anchor G x u
    · have off : ¬low G x u := fun t => du t a
      simp [keep,a,off,no a,edge,au a]
    by_cases b : anchor G x v
    · have off : ¬low G x v := fun t => dv t b
      simp [keep,a,b,off,edge,av b]
    by_cases i : low G x u
    · by_cases j : low G x v
      · simp [keep,a,b,edge,i,j,lu i,lv j]
      simp [keep,a,b,edge,i,j,lu i]; split <;> omega
    simp [keep,a,b,edge,i]
    split_ifs <;> omega
  simp [keep,edge]

end Erdos151.Order67.Master.Conflict37
