import order67_lean.master.PlainRange35
import order67_lean.master.AdaptiveUse35
import order67_lean.master.Adaptive35_44_4_5_1304_1312
import order67_lean.master.Adaptive35_44_4_5_1312_1320
import order67_lean.master.Adaptive35_44_4_5_1320_1328
import order67_lean.master.Adaptive35_50_5_5_1302_1308
import order67_lean.master.Adaptive35_50_5_5_1310_1314
import order67_lean.master.Adaptive35_52_5_5_1292_1300

namespace Erdos151.Order67.Master.Spend35
open Reduction Exterior41 Lower33 LowerPrices Sloped
variable {G : Host}


def remaining35 (e w : Int) : Prop :=
  (e = 18 ∧ 1338 ≤ w ∧ w ≤ 1390) ∨ (e = 20 ∧ 1340 ≤ w ∧ w ≤ 1384) ∨
  (e = 22 ∧ 1370 ≤ w ∧ w ≤ 1382) ∨ (e = 24 ∧ w = 1376)

/-- All pure exteriors in the excess range enter one of these four
width bands. The debt inequality and the residue class are retained. -/
theorem pure_range35 (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) (fl : WitnessCore.OrderFloor G 28)
    (p : Exterior G) (hi : exc (J G) ≤ 52) :
    Viable (exc (J G)) (debt G) (Selection.width G) ∧ remaining35 (exc (J G)) (Selection.width G) := by
  obtain ⟨v,t⟩ := plain_range35 l f stop done h fl p hi
  refine ⟨v,?_⟩
  have ub := apply_adaptive35 l f stop done h fl p v
    Adaptive.charge44_4_5_1304_1312 Adaptive.charge44_4_5_1312_1320 Adaptive.charge44_4_5_1320_1328
    Adaptive.charge50_5_5_1302_1308 Adaptive.charge50_5_5_1310_1314 Adaptive.charge52_5_5_1292_1300
  generalize exc (J G) = e, Selection.width G = w at t v ub ⊢
  obtain ⟨low,top,even,le,lim,mod4,base,price⟩ := v
  unfold remaining35
  unfold remaining at t
  by_cases sm : e ≤ 20
  · have options : e = 18 ∨ e = 20 := by omega
    rcases options with rfl|rfl <;> simp [minWidth] at base <;> omega
  omega

end Erdos151.Order67.Master.Spend35
