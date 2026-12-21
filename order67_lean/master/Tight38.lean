import order67_lean.master.Bounds38
import order67_lean.master.Bands38
import order67_lean.master.Range36
import order67_lean.master.Prices38E34T28W1282
import order67_lean.master.Prices38E34T29W1282
import order67_lean.master.Prices38E30T29W1318
import order67_lean.master.Prices38E30T28W1318
import order67_lean.master.Prices38E22T28W1320

/-! At 38 highs and at least eight crossing edges, the active excess
is at most 32. The cases of excess 30 or 32 have at most two exposed
vertices. Below these levels the limit is five. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private theorem band34T28W1282 :
    band38 p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior
      34 9 28 28 0 1282 0 0 = true := by decide +kernel

private theorem band34T29W1282 :
    band38 p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior
      34 9 29 29 0 1282 0 0 = true := by decide +kernel

private theorem band30T29W1318 :
    band38 p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior
      30 2 29 29 3 1318 0 0 = true := by decide +kernel

private theorem band30T28W1318 :
    band38 p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior
      30 2 28 28 3 1318 280000000000 2 = true := by decide +kernel

private theorem band22T28W1320 :
    band38 p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior
      22 4 28 29 6 1320 700000000000 5 = true := by decide +kernel

theorem tight38 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (eq : Reduction.highCount G = 38) (floor : WitnessCore.OrderFloor G 28)
    (many : 8 ≤ crossing G) :
    debt G ≤ 61 ∧ exc (J G) ≤ 32 ∧ count (exposed G) ≤ 5 ∧
      (30 ≤ exc (J G) → count (exposed G) ≤ 2) := by
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
  have size : 28 ≤ supportSize G := Nat.le_trans (floor Q w) (WitnessCore.order_le_supportSize w)
  have maxSize := f.top
  have lo := support22 a f floor (by omega)
  obtain ⟨_,db,large,_⟩ := bounds38 f stop done eq floor lo l.nine l.ten
  have cap := large many
  have even := f.even
  have := crossing_identity f.free
  have := full_le_debt f.free f.cap
  have gap : exc (J G) + 8 ≤ debt G := by omega
  refine ⟨db,?_⟩
  apply Classical.byContradiction
  intro bad
  by_cases big : 34 ≤ exc (J G)
  · by_cases h : supportSize G = 28
    · exact closeBand38 f stop done eq floor a.paths l gap db p38_e34T28W1282_checked
        p38_e34T28W1282_private (by rw [p38_e34T28W1282_upper]; decide) band34T28W1282
        (.inl (by omega)) (by omega) (by omega) (by decide) (by omega) (by omega)
        (by omega) (.inl rfl)
    exact closeBand38 f stop done eq floor a.paths l gap db p38_e34T29W1282_checked
      p38_e34T29W1282_private (by rw [p38_e34T29W1282_upper]; decide) band34T29W1282
      (.inl (by omega)) (by omega) (by omega) (by decide) (by omega) (by omega)
      (by omega) (.inl rfl)
  by_cases mid : 30 ≤ exc (J G)
  · by_cases h : supportSize G = 29
    · exact closeBand38 f stop done eq floor a.paths l gap db p38_e30T29W1318_checked
        p38_e30T29W1318_private (by rw [p38_e30T29W1318_upper]; decide) band30T29W1318
        (.inl (by omega)) (by omega) (by omega) (by decide) (by omega) (by omega)
        (by omega) (.inl rfl)
    exact closeBand38 f stop done eq floor a.paths l gap db p38_e30T28W1318_checked
        p38_e30T28W1318_private (by rw [p38_e30T28W1318_upper]; decide) band30T28W1318
        (.inl (by omega)) (by omega) (by omega) (by decide) (by omega) (by omega)
        (by omega) (.inr (by decide))
  have ex : ∀ Q, Witness G Q → 22 ≤ exc Q := by
    intro Q w
    have ord : order Q ≤ supportSize G := WitnessCore.order_le_supportSize w
    exact individual22 a f w (floor Q w) (by omega)
  exact closeBand38 f stop done eq floor a.paths l gap db p38_e22T28W1320_checked
      p38_e22T28W1320_private (by rw [p38_e22T28W1320_upper]; decide) band22T28W1320
      (.inr ⟨rfl,by omega,by omega,by omega,ex⟩) (by omega) (by omega) (by decide) (by omega) (by omega)
      (by omega) (.inr (by decide))
end Erdos151.Order67.Master
