import order67_lean.master.AdaptiveRoot35
import order67_lean.master.AdaptiveCheck35
import order67_lean.master.PlainUse35

/-! The same three-hit fee covers the upper excess intervals across
all their possible widths, with the slope threshold still varying. -/
namespace Erdos151.Order67.Master.Spend35
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host} {e d w b i j : Int} {hit : Nat}

private theorem skip_adaptive (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) (fl : WitnessCore.OrderFloor G 28)
    (p : Exterior G) (pr : PureRows G) (hi : exc (J G) ≤ 52)
    (ok : Adaptive.Accepts b 160 i j hit 5) :
    exc (J G) < b ∨ hitCap hit < exc (J G) ∨ Selection.width G < i ∨ j < Selection.width G := by
  apply Classical.byContradiction
  intro no
  have can : ∀ x, high G x → hit ≤ Selection.r G x → Colourable (inherited G (highExterior G x)) := by
    have lo := f.bottom
    have high : exc (J G) ≤ hitCap hit := by omega
    unfold hitCap at high
    apply hit35 f p <;> omega
  exact Adaptive.exclude f stop done h p pr (adaptive_root l f p fl hi can)
    (plain l f done p can) (by omega) (by omega) (by omega) (by omega) ok

private theorem ceiling (v : Viable e d w)
    (a : e < 44 ∨ 48 < e ∨ w < 1304 ∨ 1312 < w)
    (b : e < 44 ∨ 48 < e ∨ w < 1312 ∨ 1320 < w)
    (c : e < 44 ∨ 48 < e ∨ w < 1320 ∨ 1328 < w)
    (f : e < 50 ∨ 52 < e ∨ w < 1302 ∨ 1308 < w)
    (g : e < 50 ∨ 52 < e ∨ w < 1310 ∨ 1314 < w)
    (i : e < 52 ∨ 52 < e ∨ w < 1292 ∨ 1300 < w) :
    e < 44 := by
  obtain ⟨low,top,even,le,lim,mod4,base,price⟩ := v
  apply Int.lt_of_not_ge
  intro big
  have options : e = 44 ∨ e = 46 ∨ e = 48 ∨ e = 50 ∨ e = 52 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl <;>
    simp [minWidth] at base a b c f g i <;> omega

theorem apply_adaptive35 (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) (fl : WitnessCore.OrderFloor G 28)
    (p : Exterior G) (v : Viable (exc (J G)) (debt G) (Selection.width G))
    (cert0 : Adaptive.Accepts 44 160 1304 1312 4 5)
    (cert1 : Adaptive.Accepts 44 160 1312 1320 4 5)
    (cert2 : Adaptive.Accepts 44 160 1320 1328 4 5)
    (cert3 : Adaptive.Accepts 50 160 1302 1308 5 5)
    (cert4 : Adaptive.Accepts 50 160 1310 1314 5 5)
    (cert5 : Adaptive.Accepts 52 160 1292 1300 5 5) :
    exc (J G) < 44 := by
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  apply ceiling v
  · simpa only [show hitCap 4 = 48 by decide] using
      skip_adaptive l f stop done h fl p src.pure v.top cert0
  · simpa only [show hitCap 4 = 48 by decide] using
      skip_adaptive l f stop done h fl p src.pure v.top cert1
  · simpa only [show hitCap 4 = 48 by decide] using
      skip_adaptive l f stop done h fl p src.pure v.top cert2
  · simpa only [show hitCap 5 = 52 by decide] using
      skip_adaptive l f stop done h fl p src.pure v.top cert3
  · simpa only [show hitCap 5 = 52 by decide] using
      skip_adaptive l f stop done h fl p src.pure v.top cert4
  · simpa only [show hitCap 5 = 52 by decide] using
      skip_adaptive l f stop done h fl p src.pure v.top cert5

end Erdos151.Order67.Master.Spend35
