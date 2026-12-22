import order67_lean.master.PrivLayModel
import order67_lean.master.PrivLayCase0
import order67_lean.master.PrivLayCase1
import order67_lean.master.PrivLayCase2
import order67_lean.master.PrivLayCase3
import order67_lean.master.PrivDensity

/-! Close the four rotated triples directly on the actual comparison. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Private41
open Priv.Lay

theorem noMask17Layout : Mask17.Test := by
  intro _ F A U T D i j k _ _ _ m _ _ t r
  rcases r with ⟨u,_,_,a,b,d⟩|⟨u,_,_,a,b,d⟩|⟨u,_,a,b,d⟩|⟨u,_,a,b,d⟩
  · obtain ⟨_,w⟩ := canonical F (assign m t u a b d rfl)
    exact Case0.impossible (w.model m t)
  · obtain ⟨_,w⟩ := canonical F (assign m t u a b d rfl)
    exact Case1.impossible (w.model m t)
  · obtain ⟨_,w⟩ := canonical F (assign m t u a b d rfl)
    exact Case2.impossible (w.model m t)
  · obtain ⟨_,w⟩ := canonical F (assign m t u a b d rfl)
    exact Case3.impossible (w.model m t)

theorem noSeventeenTriple : NoMaskTriple 5 17 :=
  Mask17.noMask17 noSeventeenMasks noMask17Layout

end Erdos151.Order67.Master
