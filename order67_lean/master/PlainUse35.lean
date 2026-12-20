import order67_lean.master.Hit35
import order67_lean.master.RootAt35
import order67_lean.master.SlopeCheck35
import order67_lean.master.Viable35

/-! Convert two deletion thresholds into a single allowed excess
interval. The second deletion bound also uses the order-28 floor. -/
namespace Erdos151.Order67.Master.Spend35
open Reduction Exterior41 Lower33 LowerPrices Sloped
variable {G : Host} {e d w b i j : Int} {hit miss : Nat}

def hitCap (r : Nat) : Int :=
  if r = 0 then 0 else if r = 1 then 26 else if r = 2 then 34 else
  if r = 3 then 42 else if r = 4 then 48 else 52

def missCap (r : Nat) : Int :=
  if r = 1 then 26 else if r = 2 then 32 else if r = 3 ∨ r = 4 then 36 else
  if r = 5 ∨ r = 6 then 52 else 0

theorem skip35 (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) (fl : WitnessCore.OrderFloor G 28)
    (p : Exterior G) (pr : PureRows G) (ok : Sloped.Accepts b 160 i j hit miss) :
    exc (J G) < b ∨ hitCap hit < exc (J G) ∨ missCap miss < exc (J G) ∨
      Selection.width G < i ∨ j < Selection.width G := by
  apply Classical.byContradiction
  intro no
  have can : ∀ x, high G x → hit ≤ Selection.r G x → Colourable (inherited G (highExterior G x)) := by
    have lo := f.bottom
    have hi : exc (J G) ≤ hitCap hit := by omega
    unfold hitCap at hi
    apply hit35 f p <;> omega
  have lo := f.bottom
  have hi : exc (J G) ≤ missCap miss := by omega
  unfold missCap at hi
  have span : ∀ Q, Witness G Q → supportSize G + 1 ≤ order Q + miss := by
    by_cases big : 5 ≤ miss
    · intro Q w
      have s := p.size
      have : 28 ≤ order Q := fl Q w
      omega
    apply short35 f p <;> omega
  exact Sloped.exclude f stop done h p pr (rootAt l f p can span (by omega))
    (plain l f done p can) (by omega) (by omega) (by omega) (by omega) ok

def remaining (e w : Int) : Prop :=
  e ≤ 20 ∨ (e = 22 ∧ 1370 ≤ w ∧ w ≤ 1382) ∨ (e = 24 ∧ w = 1376) ∨ 44 ≤ e

set_option maxHeartbeats 1800000 in
theorem narrow35 (v : Viable e d w)
    (a : e < 22 ∨ 26 < e ∨ w < 0 ∨ 1358 < w)
    (b : e < 22 ∨ 26 < e ∨ w < 1362 ∨ 1362 < w)
    (c : e < 22 ∨ 26 < e ∨ w < 1366 ∨ 1366 < w)
    (d₁ : e < 24 ∨ 26 < e ∨ w < 1358 ∨ 1364 < w)
    (d₂ : e < 24 ∨ 26 < e ∨ w < 1368 ∨ 1368 < w)
    (d₃ : e < 24 ∨ 26 < e ∨ w < 1372 ∨ 1372 < w)
    (f : e < 26 ∨ 26 < e ∨ w < 1366 ∨ 1370 < w)
    (g : e < 28 ∨ 32 < e ∨ w < 1336 ∨ 1354 < w)
    (i : e < 28 ∨ 32 < e ∨ w < 1356 ∨ 1364 < w)
    (j : e < 28 ∨ 32 < e ∨ w < 1366 ∨ 1368 < w)
    (k : e < 34 ∨ 42 < e ∨ w < 1338 ∨ 1354 < w)
    (m : e < 40 ∨ 42 < e ∨ w < 1310 ∨ 1336 < w) :
    remaining e w := by
  obtain ⟨low,top,even,le,lim,mod4,base,price⟩ := v
  unfold remaining
  by_cases lt : e ≤ 20
  · exact .inl lt
  by_cases gt : 44 ≤ e
  · exact .inr (.inr (.inr gt))
  have options : e = 22 ∨ e = 24 ∨ e = 26 ∨ e = 28 ∨ e = 30 ∨ e = 32 ∨
      e = 34 ∨ e = 36 ∨ e = 38 ∨ e = 40 ∨ e = 42 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [minWidth] at base a b c d₁ d₂ d₃ f g i j k m <;> omega

end Erdos151.Order67.Master.Spend35
