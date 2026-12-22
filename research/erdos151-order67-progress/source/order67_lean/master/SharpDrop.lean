import order67_lean.master.EndpointGain
import order67_lean.master.TenDrop22

/-! The twelve possible deletion sizes at order 32. At two
omissions the light diamond restricts the three retained degrees.
Use the stronger endpoint gain there and the ordinary gain elsewhere. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 PathRank
open private ends turanCost sparseCost from order67_lean.pathrank.Drop

private theorem net_end {r : Int} (x : Position 1 r) (lo : 6 ≤ x.K) :
    x.net - rebate x.k ≤ 4518 ∧ (7 ≤ x.K → x.net - rebate x.k ≤ 3426) := by
  have nonneg : 0 ≤ rebate x.k := by unfold rebate; split <;> decide
  by_cases large : 8 ≤ x.K
  · have b : x.net ≤ 2504 := x.bound (j := 8) (by decide) (by decide) large
    omega
  have lower := x.minDeg
  have upper := x.sub
  by_cases small : x.k = 5
  · have g : x.g ≤ 204 := by have := x.price; rw [small] at this; exact this
    unfold Position.net
    omega
  have b : x.net ≤ 4584 := x.bound (j := 6) (by decide) (by decide) lo
  rw [rebate,if_pos (show x.k = 6 ∨ x.k = 7 by omega)]
  refine ⟨by omega,fun h => ?_⟩
  have q : x.net ≤ 3492 := x.bound (j := 7) (by decide) (by decide) h
  omega

theorem sharp_drop32 {n F : Int} (D : DropData n F) (size : n = 32) (top : F ≤ 20)
    (rank : 1524*D.L ≥ 760*D.W -
      (sharpGain D.a.k 1 + sharpGain D.b.k 2 + sharpGain D.c.k 1))
    (exactA : D.a.g = gain D.a.k 1) (exactB : D.b.g = gain D.b.k 2)
    (exactC : D.c.g = gain D.c.k 1)
    (ten : D.r = 10 → 22 ≤ D.Δ) (eleven : D.r = 11 → 22 ≤ D.Δ)
    (twelve : D.r = 12 → 22 ≤ D.Δ) : False := by
  have sz := D.size
  have piv := D.pivot (by omega)
  have p := D.pair
  have costs := D.internal
  have heavy := D.heavy
  have tur := D.turan
  have c := D.combined
  have ha := ends D.a
  have hc := ends D.c
  have hb : D.b.net ≤ 6354 := D.b.bound (j := 4) (by decide) (by decide)
    (Int.le_trans D.b.minDeg D.b.sub)
  have cap : D.Δ ≤ 21 := by omega
  have limit : D.r ≤ 9 := by omega
  by_cases two : D.r = 2
  · have ka := D.a.induced
    have kb := D.b.induced
    have kc := D.c.induced
    obtain ⟨al,ah⟩ := net_end D.a (by omega)
    obtain ⟨cl,ch⟩ := net_end D.c (by omega)
    have bl : D.b.net ≤ 4464 := D.b.bound (j := 6) (by decide) (by decide) (by omega)
    have bh : 7 ≤ D.b.K → D.b.net ≤ 3372 :=
      fun h => D.b.bound (j := 7) (by decide) (by decide) h
    have eq : 1524*D.Δ ≤ 1524*F - 760*D.W +
        (D.a.net - rebate D.a.k) + D.b.net + (D.c.net - rebate D.c.k) := by
      simp only [sharpGain,if_true,show (2:Int) ≠ 1 by decide,if_false,Int.sub_zero,
        ← exactA,← exactB,← exactC] at rank
      have := D.loss
      unfold Position.net
      omega
    rw [two] at tur
    have dia := D.diamond two
    omega
  by_cases three : D.r = 3
  · have kb := D.b.induced
    have b : D.b.net ≤ 5556 := D.b.bound (j := 5) (by decide) (by decide) (by omega)
    rw [three] at tur
    omega
  by_cases nine : D.r = 9
  · have := sparseCost (.inl nine) heavy tur (by omega) (D.light (by omega))
    omega
  have := turanCost tur (by omega) (by omega)
  omega

end Erdos151.Order67.Master
