import order67_lean.master.PairApply38
import order67_lean.master.Pair34Price0
import order67_lean.master.Pair34Price1
import order67_lean.master.Pair34Price2

/-! The excess at order twenty-nine is below thirty-four, irrespective
of whether a witness omits one of the active vertices. -/
namespace Erdos151.Order67.Master.Spend38
open Reduction Exterior41 Lower33 LowerPrices Sloped Conflict37
open scoped Classical
open private double_cap width_bounds bare_bounds from order67_lean.master.CnfApply38
variable {G : Host}

theorem nonspan34 (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 38) (p : Exterior G) (fl : WitnessCore.OrderFloor G 28)
    (lo : 34 ≤ exc (J G)) (hi : exc (J G) ≤ 52) : False := by
  by_cases highExcess : 36 ≤ exc (J G)
  · exact nonspan l f stop done h p fl highExcess hi
  have sz : supportSize G = 29 := by have := p.size; omega
  have can (x : V) (_h : high G x) (r : 2 ≤ Selection.r G x) :
      Colourable (inherited G (highExterior G x)) := by
    by_contra bad
    obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
    have b : order Q + Selection.r G x ≤ supportSize G :=
      count_disjoint_le (fun _ h => WitnessCore.support_sub_active w h) (fun _ h => h.1)
        (fun y a b => (s y a).2.2 b.2.1)
    have : 28 ≤ order Q := fl Q w
    omega
  have part : Initial34.Partition G := by
    intro x
    constructor
    · intro off
      change 6 ≤ Reduction.bareDegree G x
      rw [← p.pure x off]
      exact degree_ge f.free f.cap done _
    exact fun hv a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hv
  have w := width_bounds f
  have b := bare_bounds p part (by omega)
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have rt : RootAt G 2 2 := rootAt l f p can (fun Q w => by have : 28 ≤ order Q := fl Q w; omega) (by decide)
  have sl := plain l f done p can
  have bill := Spend38.demand_bound f p done part src.pure
  have even := evenB G
  have apply_price (lim target : Int) (cap : B G ≤ 2*lim)
      (cert : Conflict.Pair.Accepts 29 38 34 52 0 1742 34 lim target) : B G < 2*target := by
    rw [←sz, ←h] at cert
    exact Conflict.Pair.exclude (double_cap f stop p) f stop done p src.pure cap bill rt sl lo hi
      w.1 w.2 (Int.le_trans lo (internal_le_debt f.free f.cap)) cert
  have first := apply_price 80 6 (by omega) Conflict.Pair.charge38_34_0_1742_80_6
  have second := apply_price 5 4 (by omega) Conflict.Pair.charge38_34_0_1742_5_4
  have third := apply_price 3 0 (by omega) Conflict.Pair.charge38_34_0_1742_3_0
  omega

end Erdos151.Order67.Master.Spend38
#print axioms Erdos151.Order67.Master.Spend38.nonspan34
