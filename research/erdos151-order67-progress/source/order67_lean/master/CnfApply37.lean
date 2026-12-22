import order67_lean.master.CnfCheck37
import order67_lean.master.CnfBill37
import order67_lean.master.PlainApply37
import order67_lean.master.H37Parity

/-! Refine the internal bare-edge ceiling until it becomes negative.
The congruence of the width leaves only six possible widths. -/
namespace Erdos151.Order67.Master.Spend37
open Reduction Exterior41 LowerPrices Lower33 Sloped Conflict37
open scoped Classical
open private double_cap from order67_lean.master.PlainApply37
variable {G : Host}

private theorem nonneg (G : Host) : 0 ≤ B G := by
  unfold B
  rw [← total_zero]
  apply Exterior41.total_le
  intro v
  have := highBare_le G v
  unfold keep
  split <;> omega

set_option maxHeartbeats 2500000 in
theorem apply_conflict37 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 37) (fl : WitnessCore.OrderFloor G 28)
    (p : Exterior G) (eq : exc (J G) = 26) (ub : debt G ≤ 57)
    (base : B G ≤ 30) (lo : 1370 ≤ Selection.width G) (hi : Selection.width G ≤ 1390)
    (a0 : Conflict.Accepts 26 1370 26 15 0)
    (b0 : Conflict.Accepts 26 1374 26 15 4)
    (b1 : Conflict.Accepts 26 1374 26 3 0)
    (c0 : Conflict.Accepts 26 1378 26 15 8)
    (c1 : Conflict.Accepts 26 1378 26 7 6)
    (c2 : Conflict.Accepts 26 1378 26 5 0)
    (d0 : Conflict.Accepts 26 1382 26 15 9)
    (d1 : Conflict.Accepts 26 1382 26 8 0)
    (e0 : Conflict.Accepts 26 1386 26 15 0)
    (f0 : Conflict.Accepts 26 1390 26 15 0) : False := by
  have v := viable37 l f stop done h p (by omega) ub
  have part : Initial34.Partition G := by
    intro x
    constructor
    · intro off
      change 6 ≤ Reduction.bareDegree G x
      rw [← p.pure x off]
      exact degree_ge f.free f.cap done _
    exact fun hv a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hv
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have can : ∀ x, high G x → 1 ≤ Selection.r G x → Colourable (inherited G (highExterior G x)) :=
    hit37 a f p fl (by omega) (by omega) (by omega)
  have span := short37 (miss := 1) a f p fl (by omega) (by omega) (by omega)
  have rt : RootAt G 1 1 := rootAt l f p can span (by decide)
  have sl := plain l f done p can
  have bill := demand_bound f p done part src.pure
  have test {w cap target : Int} (cert : Conflict.Accepts 26 w 26 cap target) :
      Selection.width G ≠ w ∨ 2*cap < B G ∨ B G < 2*target := by
    by_contra no
    have := v.debt
    have price := Conflict.exclude (double_cap f stop p) f stop done h p src.pure
      (by omega : B G ≤ 2*cap) bill rt sl eq (by omega : Selection.width G = w) (by omega) cert
    omega
  have av := test a0
  have bv := test b0
  have bw := test b1
  have cv := test c0
  have cw := test c1
  have cx := test c2
  have dv := test d0
  have dw := test d1
  have ev := test e0
  have fv := test f0
  have := nonneg G
  have := evenB G
  have := v.residue
  omega

end Erdos151.Order67.Master.Spend37
