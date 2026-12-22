import order67_lean.master.Exterior37
import order67_lean.master.SlopeCheck37
import order67_lean.master.Viable37

/-! Convert two deletion thresholds into a single allowed excess
interval. The second deletion bound also uses the order-28 floor. -/
namespace Erdos151.Order67.Master.Spend37
open Reduction Exterior41 Lower33 LowerPrices Sloped
variable {G : Host} {e d w b i j : Int} {hit miss : Nat}

def hitCap (r : Nat) : Int :=
  if r = 0 then 0 else if r = 1 then 28 else if r = 2 then 36 else 88

def missCap (r : Nat) : Int :=
  if r = 1 then 28 else if r = 2 then 34 else if r = 3 then 88 else 0

theorem skip37 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 37) (fl : WitnessCore.OrderFloor G 28)
    (p : Exterior G) (pr : PureRows G) (ok : Sloped.Accepts b 160 i j hit miss) :
    exc (J G) < b ∨ hitCap hit < exc (J G) ∨ missCap miss < exc (J G) ∨
      Selection.width G < i ∨ j < Selection.width G := by
  apply Classical.byContradiction
  intro no
  have can : ∀ x, high G x → hit ≤ Selection.r G x → Colourable (inherited G (highExterior G x)) := by
    have lo := f.bottom
    have hi : exc (J G) ≤ hitCap hit := by omega
    unfold hitCap at hi
    apply hit37 a f p fl <;> omega
  have lo := f.bottom
  have hi : exc (J G) ≤ missCap miss := by omega
  unfold missCap at hi
  have span : ∀ Q, Witness G Q → supportSize G + 1 ≤ order Q + min miss 4 := by
    apply short37 a f p fl <;> omega
  exact Sloped.exclude f stop done h p pr (rootAt l f p can span (by omega))
    (plain l f done p can) (by omega) (by omega) (by omega) (by omega) ok

end Erdos151.Order67.Master.Spend37
