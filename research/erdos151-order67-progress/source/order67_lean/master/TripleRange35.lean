import order67_lean.master.SparseRange35
import order67_lean.master.TripleRows35
import order67_lean.master.TripleCert35_Pair
import order67_lean.master.TripleCert35_Triple

/-! Width 1378 also forces an eight-double root. The two prices
distinguish whether two active vertices have at most one high contact. -/
namespace Erdos151.Order67.Master.Spend35
open Reduction Exterior41 Lower33 LowerPrices Sloped
variable {G : Host}

theorem triple_range35 (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) (fl : WitnessCore.OrderFloor G 28)
    (p : Exterior G) (he : exc (J G) = 22) : busyRoot35 G 8 := by
  obtain ⟨seven,rem⟩ := sparse_range35 l f stop done h fl p he
  rcases rem with hw|hw
  · apply Classical.byContradiction
    intro no
    have bound (x : V) (hx : Reduction.bareDegree G x = 12) (z : noContact G x = 3) :
        1 + count (double35 G x) ≤ 8 := by
      have : ¬ 8 ≤ count (double35 G x) := fun k => no ⟨x,hx,z,k⟩
      omega
    obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
    have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
    have lo := f.bottom
    have can : ∀ x, high G x → 1 ≤ Selection.r G x → Colourable (inherited G (highExterior G x)) := by
      apply hit35 f p <;> omega
    have span : ∀ Q, Witness G Q → supportSize G + 1 ≤ order Q + 1 := by
      apply short35 f p <;> omega
    have base := rootAt l f p can (miss := 1) span (by omega)
    have rows := plain l f done p can
    by_cases sz : 2 ≤ count (sparse35 G 1)
    · exact Busy.pair_exclude bound sz f stop done h p src.pure base rows he hw Busy.chargePair
    obtain ⟨x,hx,z,k⟩ := seven
    have tri : busyTri35 G 2 := busy_triangle35 f done p hx z (by omega)
    exact Busy.triple_exclude bound tri (by omega) f stop done h p src.pure base rows he hw Busy.chargeTriple
  exact hw

end Erdos151.Order67.Master.Spend35
