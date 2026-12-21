import order67_lean.master.SlotCheck37
import order67_lean.master.CnfBill37
import order67_lean.master.PlainApply37
import order67_lean.master.H37Parity

/-! Refine the internal bare-edge ceiling until it becomes negative.
The congruence of the width leaves only nine possible widths. -/
namespace Erdos151.Order67.Master.Spend37
open Reduction Exterior41 LowerPrices Lower33 Sloped Conflict37
open scoped Classical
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
theorem apply_slots37 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 37) (fl : WitnessCore.OrderFloor G 28)
    (p : Exterior G) (eq : exc (J G) = 24) (lb : 25 ≤ debt G) (ub : debt G ≤ 57)
    (base : B G ≤ 32) (lo : 1364 ≤ Selection.width G) (hi : Selection.width G ≤ 1396)
    (c0 : Slots.Accepts 24 1364 25 16 0)
    (c1 : Slots.Accepts 24 1368 25 16 0)
    (c2 : Slots.Accepts 24 1372 25 16 6)
    (c3 : Slots.Accepts 24 1372 25 5 0)
    (c4 : Slots.Accepts 24 1376 25 16 7)
    (c5 : Slots.Accepts 24 1376 25 6 6)
    (c6 : Slots.Accepts 24 1376 25 5 5)
    (c7 : Slots.Accepts 24 1376 25 4 0)
    (c8 : Slots.Accepts 24 1380 25 16 8)
    (c9 : Slots.Accepts 24 1380 25 7 0)
    (c10 : Slots.Accepts 24 1384 25 16 0)
    (c11 : Slots.Accepts 24 1388 25 16 0)
    (c12 : Slots.Accepts 24 1392 25 16 0)
    (c13 : Slots.Accepts 24 1396 25 16 0) : False := by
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
  have sl := debt_plain l f done p can
  have bill := demand_bound f p done part src.pure
  have test {w cap target : Int} (cert : Slots.Accepts 24 w 25 cap target) :
      Selection.width G ≠ w ∨ 2*cap < B G ∨ B G < 2*target := by
    by_contra no
    have := v.debt
    have price := Slots.exclude f stop done h p src.pure
      (by omega : B G ≤ 2*cap) bill rt sl eq (by omega : Selection.width G = w) (by omega) cert
    omega
  have a0 := test c0
  have a1 := test c1
  have a2 := test c2
  have a3 := test c3
  have a4 := test c4
  have a5 := test c5
  have a6 := test c6
  have a7 := test c7
  have a8 := test c8
  have a9 := test c9
  have a10 := test c10
  have a11 := test c11
  have a12 := test c12
  have a13 := test c13
  have := nonneg G
  have := evenB G
  have := v.residue
  omega

end Erdos151.Order67.Master.Spend37
