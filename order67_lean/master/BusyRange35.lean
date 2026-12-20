import order67_lean.master.PureRange35
import order67_lean.master.BusyRows35
import order67_lean.master.BusyCert35_22
import order67_lean.master.BusyCert35_24

/-! Eliminate the last width at excess 24 and the first one at 22. -/
namespace Erdos151.Order67.Master.Spend35
open Reduction Exterior41 Lower33 LowerPrices Sloped
variable {G : Host}

theorem busy_exclude35 (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) (p : Exterior G) {e w : Int}
    (he : exc (J G) = e) (hw : Selection.width G = w) (hi : e ≤ 26)
    (ok : Busy.Accepts e w) : False := by
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have lo := f.bottom
  have can : ∀ x, high G x → 1 ≤ Selection.r G x → Colourable (inherited G (highExterior G x)) := by
    apply hit35 f p <;> omega
  have span : ∀ Q, Witness G Q → supportSize G + 1 ≤ order Q + 1 := by
    apply short35 f p <;> omega
  exact Busy.exclude Busy.busy_rows f stop done h p src.pure
    (rootAt l f p can span (by omega)) (plain l f done p can) he hw ok

theorem busy_range35 (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) (fl : WitnessCore.OrderFloor G 28)
    (p : Exterior G) (hi : exc (J G) ≤ 52) :
    exc (J G) ≤ 20 ∨ (exc (J G) = 22 ∧ (Selection.width G = 1374 ∨
      Selection.width G = 1378 ∨ Selection.width G = 1382)) := by
  obtain ⟨v,r⟩ := pure_range35 l f stop done h fl p hi
  have a (he : exc (J G) = 22) (hw : Selection.width G = 1370) :=
    busy_exclude35 l f stop done h p he hw (by decide) Busy.charge22
  have c (he : exc (J G) = 24) (hw : Selection.width G = 1376) :=
    busy_exclude35 l f stop done h p he hw (by decide) Busy.charge24
  obtain ⟨_,_,_,_,_,mod4,_,_⟩ := v
  unfold remaining35 at r
  have na : ¬ (exc (J G) = 22 ∧ Selection.width G = 1370) := fun z => a z.1 z.2
  have nc : ¬ (exc (J G) = 24 ∧ Selection.width G = 1376) := fun z => c z.1 z.2
  omega

end Erdos151.Order67.Master.Spend35
