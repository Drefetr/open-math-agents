import order67_lean.master.Full33
import order67_lean.master.BareRows
import order67_lean.master.Lower

/-! Use the order floor of 28, and charge the difference between
active debt and internal excess to a specified interval. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

def band33 (c : Book) (a : AcrossRates) (m start : Int) (num : Nat) (q r : Int) (b : Nat := 28) : Bool :=
  ((List.range (68-b-c.H)).all fun i =>
    let t : Int := b+i
    decide (m ≤ c.live*t + 4 * (a.ai2 : Int) * t * (67 - (c.H : Int) - t))) &&
  (List.range num).all fun i =>
    let e := start + 2*(i : Int)
    (List.range (min r (185-e)-q+1).toNat).all fun j =>
      let d := e + q + (j : Int)
      decide (scale * (3 * loss32 e d) - (m + c.e*e + c.debt*d) + c.one - a.xa*e ≤ c.f.cut)

theorem band33_sound {G : Host} {c : Book} {a : AcrossRates} {m start : Int} {num : Nat} {q r : Int} {b : Nat}
    (check : band33 c a m start num q r b = true) (floor : b ≤ supportSize G)
    (size : supportSize G + c.H ≤ 67)
    (lo : start ≤ exc (J G)) (hi : exc (J G) < start + 2 * (num : Int))
    (even : (exc (J G) - start) % 2 = 0)
    (bottom : exc (J G) + q ≤ debt G) (top : debt G ≤ exc (J G) + r) (total : debt G ≤ 185) :
    scale * (3 * loss32 (exc (J G)) (debt G)) - livePrice c G + c.one -
      acrossCost a c.H (supportSize G) (exc (J G)) ≤ c.f.cut := by
  simp only [band33,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at check
  have ord := check.1 (supportSize G - b) (by omega)
  rw [show (b : Int) + ((supportSize G - b : Nat) : Int) = supportSize G by omega] at ord
  have test := check.2 ((exc (J G) - start) / 2).toNat (by omega)
  rw [show start + 2 * (((exc (J G) - start) / 2).toNat : Int) = exc (J G) by omega] at test
  have cut := test (debt G - exc (J G) - q).toNat (by omega)
  rw [show exc (J G) + q + ((debt G - exc (J G) - q).toNat : Int) = debt G by omega] at cut
  unfold livePrice acrossCost
  omega

theorem ceiling33 (k : K4Free G) (cap : Cap G)
    (size : Reduction.highCount G = 33) {r : V → Nat} (L : Links G r)
    (h : ReducedInputs L) : full G ≤ 80 ∧ exc (J G) ≤ 80 := by
  have u := reduced_bound k cap size L h full33Checked
  have eq : value full33Book G r = full G := by
    apply total_congr
    intro v
    have mk : degree G v - Reduction.bareDegree G v = degree (marked G) v := by
      have := degree_split G v
      omega
    have mode : full33Book.slice = false := rfl
    by_cases a : active G v <;> simp [points,mode,key,mk,keep,a]
  rw [eq] at u
  change 100000000 * full G +
    ((-29419831) * 33 + (-209297089) * (67 - 33) + 0 - 0) +
    (0 * (supportSize G : Int) + 0 * exc (J G) + 0 * debt G) ≤
      full33Book.f.correction - 0 at u
  rw [show full33Book.f.correction = 18043 by decide +kernel] at u
  have := crossing_identity k
  have := crossing_nonneg G
  have := internal_even G
  constructor <;> omega

end Erdos151.Order67.Master
