import order67_lean.master.BusyRange35
import order67_lean.master.SparseRows35
import order67_lean.master.SparseCert35_1374
import order67_lean.master.SparseCert35_1378
import order67_lean.master.SparseCert35_1382
import order67_lean.master.SparseCert35_one1374
import order67_lean.master.SparseCert35_one1382

/-! The residual three widths at excess 22 force a pure twelve with three
uncovered outsiders and at least seven double groups of low users. -/
namespace Erdos151.Order67.Master.Spend35
open Reduction Exterior41 Lower33 LowerPrices Sloped
variable {G : Host}

def busyRoot35 (G : Host) (k : Nat) : Prop :=
  ∃ x, Reduction.bareDegree G x = 12 ∧ noContact G x = 3 ∧ k ≤ count (double35 G x)

theorem sparse_range35 (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) (fl : WitnessCore.OrderFloor G 28)
    (p : Exterior G) (he : exc (J G) = 22) :
    busyRoot35 G 7 ∧ (Selection.width G = 1378 ∨ busyRoot35 G 8) := by
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have lo := f.bottom
  have can : ∀ x, high G x → 1 ≤ Selection.r G x → Colourable (inherited G (highExterior G x)) := by
    apply hit35 f p <;> omega
  have span : ∀ Q, Witness G Q → supportSize G + 1 ≤ order Q + 1 := by
    apply short35 f p <;> omega
  have base := rootAt l f p can (miss := 1) span (by omega)
  have rows := plain l f done p can
  have widths := (busy_range35 l f stop done h fl p (by omega)).resolve_left (by omega)
  have cap {n k : Nat} (eq : n + k = 9) (bad : ¬ busyRoot35 G k)
      (x : V) (a : Reduction.bareDegree G x = 12) (z : noContact G x = 3) :
      n + count (double35 G x) ≤ 8 := by
    have : ¬ k ≤ count (double35 G x) := fun hk => bad ⟨x,a,z,hk⟩
    omega
  have tri : busyRoot35 G 7 := by
    apply Classical.byContradiction
    intro none
    rcases widths.2 with hw|hw|hw
    · exact Busy.sparse_exclude (cap rfl none) f stop done h p src.pure base rows he hw Busy.charge1374
    · exact Busy.sparse_exclude (cap rfl none) f stop done h p src.pure base rows he hw Busy.charge1378
    exact Busy.sparse_exclude (cap rfl none) f stop done h p src.pure base rows he hw Busy.charge1382
  have first : busyTri35 G 2 := by
    obtain ⟨x,hx,z,k⟩ := tri
    exact busy_triangle35 f done p hx z (by omega)
  refine ⟨tri,?_⟩
  rcases widths.2 with hw|hw|hw
  · exact .inr (Classical.byContradiction fun none =>
      Busy.sparse_extra (cap rfl none) first f stop done h p src.pure base rows he hw Busy.chargeone1374)
  · exact .inl hw
  exact .inr (Classical.byContradiction fun none =>
    Busy.sparse_exclude (cap rfl none) f stop done h p src.pure base rows he hw Busy.chargeone1382)

end Erdos151.Order67.Master.Spend35
