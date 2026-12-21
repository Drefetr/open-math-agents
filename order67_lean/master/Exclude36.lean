import order67_lean.master.OrderThirtyOne
import order67_lean.master.LooseCharge36
import order67_lean.master.LooseCert36_1372
import order67_lean.master.LooseCert36_1376
import order67_lean.master.LooseCert36_1380

/-! On the last pure exterior every active degree is thirteen.
Charge the double groups to their uncovered low vertices and apply
the three price systems with that same choice of graph. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices Spend36
open Spend36.Sloped

theorem exclude36 {G : Host} (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (fl : WitnessCore.OrderFloor G 28) (h : Reduction.highCount G = 36) :
    False := by
  obtain ⟨p,_,he,hd,sf,width,bound,_⟩ := last36 a l f stop done fl h
  have full (v : V) (hv : active G v) : degree G v = 13 := by
    have zero := Weighted27.Ramsey.pointwise_zero (f := fun u => keep (active G u)
      (13 - (degree G u : Int))) (by
        intro i
        have := degree_le f.free f.cap i
        unfold keep; split <;> omega) sf v
    rw [keep,if_pos hv] at zero
    omega
  have charges := Loose.charges f p stop done full
  obtain ⟨_,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have can : ∀ x, high G x → 1 ≤ Selection.r G x → Colourable (inherited G (highExterior G x)) := by
    apply hit36 f p fl <;> omega
  have span : ∀ Q, Witness G Q → supportSize G + 1 ≤ order Q + min 1 4 := by
    apply short36 f p fl <;> omega
  have root := rootAt l f p (miss := 1) can span fl (by omega)
  have slopes := plain l f done p can
  have deny {w : Int} (hw : Selection.width G = w) (ok : Occupancy.Accepts 7 24 w 24) :=
    Occupancy.exclude bound charges f stop done h p src.pure root slopes he hw hd.ge ok
  rcases width with left|mid|right
  · exact deny left Occupancy.charge1372
  · exact deny mid Occupancy.charge1376
  exact deny right Occupancy.charge1380

end Erdos151.Order67.Master
