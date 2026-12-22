import order67_lean.master.QuarterGeometry34
import order67_lean.master.FlexTransfer
import order67_lean.master.OmitCaps34
import order67_lean.master.OmitQuarter
import order67_lean.master.LinkUpper

/-! Delete a pure root and its neighbours. When at least one active
vertex disappears, trim the surviving marks simultaneously. Both
comparison charges then use the same link surplus on each spoke. -/
namespace Erdos151.Order67.Master.Spend34
open Reduction Exterior41 Lower33 LowerPrices Sloped.Flex
variable {G : Host} {x : V}

private theorem quarter (f : Facts G) (stop : NoSigning G) (p : Exterior G)
    (hi : exc (J G) ≤ 20) (lower : 0 ≤ rho G) (hx : high G x) (hit : 0 < Selection.r G x) :
    ∃ (D : Host) (c : Paint), Trim.Valid G (highExterior G x) D c ∧
      neighbours (Selection.bareNet G) (k G) x - rho G ≤
        2*(mass (marked G) (highExterior G x) (highExterior G x) -
          mass D (highExterior G x) (highExterior G x)) := by
  have good : Colourable (inherited G (highExterior G x)) := by
    apply Classical.byContradiction
    intro no
    have survives (y : V) (h : active G y) :=
      WitnessCore.live_subset (Initial34.all_live f (by omega) no h)
    have miss : Selection.r G x = 0 := count_empty fun y e => (survives y e.1).2.2 e.2.1
    omega
  obtain ⟨c,proper⟩ := good
  obtain ⟨e,mid,big⟩ := omit_edge_caps f p hi hx hit lower (link_upper f.free f.cap stop)
  obtain ⟨D,paint,paid⟩ := omit_quarter f.free proper e mid big
  rw [omit_k f p hx] at paid
  exact ⟨D,c,paint,paid⟩

theorem quarter_root (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (_done : Complete G) (p : Exterior G) (hi : exc (J G) ≤ 20) (lower : 0 ≤ rho G) : RowBound G := by
  intro x hx
  by_cases hit : 0 < Selection.r G x
  · obtain ⟨D,c,paint,paid⟩ := quarter f stop p hi lower hx hit
    have bill := retained_root l f p hx paint paid
    rw [if_pos hit]
    simp only [PurePrices.fee,if_neg (Nat.ne_of_gt hit),Bool.false_eq_true,if_false]
    omega
  rw [if_neg hit]
  have := root a l f p (by omega) x hx
  omega

theorem quarter_slope (_a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (p : Exterior G) (hi : exc (J G) ≤ 20) (lower : 0 ≤ rho G) : SlopeBound G := by
  intro x hx hit u v a b uv nv ok ok'
  obtain ⟨D,c,paint,paid⟩ := quarter f stop p hi lower hx hit
  have := retained_slope l f done p hx paint paid u v a b uv nv ok ok'
  rw [Int.mul_sub u] at this ⊢
  omega

end Erdos151.Order67.Master.Spend34
