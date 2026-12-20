import order67_lean.master.RoundCheck35
import order67_lean.master.RoundCert35
import order67_lean.master.SparseRange35

/-! At excess 22 every remaining width forces the same eight double groups. -/
namespace Erdos151.Order67.Master.Spend35
open Reduction Exterior41 Lower33 LowerPrices Sloped

theorem rounded_range35 {G : Host} (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) (fl : WitnessCore.OrderFloor G 28)
    (p : Exterior G) (he : exc (J G) = 22) : busyRoot35 G 8 := by
  rcases (sparse_range35 l f stop done h fl p he).2 with hw|enough
  · apply Classical.byContradiction
    intro none
    obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
    have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
    have can : ∀ x, high G x → 1 ≤ Selection.r G x →
        Colourable (inherited G (highExterior G x)) := by
      apply hit35 f p <;> omega
    have span : ∀ Q, Witness G Q → supportSize G + 1 ≤ order Q + 1 := by
      apply short35 f p <;> omega
    have base := rootAt l f p can (miss := 1) span (by omega)
    have rows := plain l f done p can
    refine Busy.Rounded.exclude ?_ f stop done h p src.pure base rows he hw Busy.Rounded.charge1378
    intro x a z
    have : ¬ 8 ≤ count (double35 G x) := fun hk => none ⟨x,a,z,hk⟩
    omega
  exact enough

end Erdos151.Order67.Master.Spend35
