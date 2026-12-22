import order67_lean.master.SevenCut
import order67_lean.master.Prices32E18
import order67_lean.master.Upper32
import order67_lean.master.MiddleCut

/-! A single signed price excludes a debt of eight or more above
the internal excess. The seven-cut argument then applies to the remaining crossings. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices

def debtGrid (c : Book) (a : AcrossRates) (m start : Int) (num : Nat) (F : CostTable := loss30) : Bool :=
  ((List.range (41-c.H)).all fun i =>
    let t : Int := 27+i
    decide (m ≤ c.live*t + 4 * (a.ai2 : Int) * t * (67 - (c.H : Int) - t))) &&
  (List.range num).all fun i =>
    let e := start + 2*(i : Int)
    (List.range (178-e).toNat).all fun j =>
      let d := e + 8 + (j : Int)
      decide (scale * (3 * F e d) - (m + c.e*e + c.debt*d) + c.one - a.xa*e ≤ c.f.cut)

theorem debtGrid_sound {G : Host} {c : Book} {a : AcrossRates} {m start : Int} {num : Nat} {F : CostTable}
    (check : debtGrid c a m start num F = true) (floor : 27 ≤ supportSize G)
    (size : supportSize G + c.H ≤ 67)
    (lo : start ≤ exc (J G)) (hi : exc (J G) < start + 2 * (num : Int))
    (even : (exc (J G) - start) % 2 = 0)
    (bottom : exc (J G) + 8 ≤ debt G) (top : debt G ≤ 185) :
    scale * (3 * F (exc (J G)) (debt G)) - livePrice c G + c.one -
      acrossCost a c.H (supportSize G) (exc (J G)) ≤ c.f.cut := by
  simp only [debtGrid,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at check
  have ord := check.1 (supportSize G - 27) (by omega)
  rw [show 27 + ((supportSize G - 27 : Nat) : Int) = supportSize G by omega] at ord
  have test := check.2 ((exc (J G) - start) / 2).toNat (by omega)
  rw [show start + 2 * (((exc (J G) - start) / 2).toNat : Int) = exc (J G) by omega] at test
  have cut := test (debt G - exc (J G) - 8).toNat (by omega)
  rw [show exc (J G) + 8 + ((debt G - exc (J G) - 8).toNat : Int) = debt G by omega] at cut
  unfold livePrice acrossCost
  omega

set_option maxHeartbeats 10000000
set_option maxRecDepth 4096

theorem debt32_test : debtGrid p32_e18 p32_e18Root 5026164406722 18 2 loss32 = true :=
  by decide +kernel

variable {G : Host} {r : V → Nat}
theorem debt32 (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (bad : ¬ Colourable (marked G)) (eq : highCount G = 32)
    (tables : ShortTables) (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (size : 27 ≤ supportSize G) (lo : 18 ≤ exc (J G)) (hi : exc (J G) ≤ 20)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (L : Links G r) (h : Inputs L) (ret : ∀ v, Retains G v (r v)) :
    debt G ≤ exc (J G) + 7 := by
  have := support_bound k cap
  have paid := force32_payment k cap stop bad (by omega) fl ex (by omega) nine ten ret
  have debtHi := debt_upper G
  have even := internal_even G
  have cost := across_bound (c := p32_e18) k cap tables fl ex (by omega) L
    (Selection32.validReduced12 nine ten) eq p32_e18Root
    (show 67 ≤ 8 + 32 + supportSize G by omega) ⟨hi,by decide +kernel⟩
  apply Int.le_of_not_gt
  intro big
  have cut := debtGrid_sound debt32_test size (show supportSize G + 32 ≤ 67 by omega)
    lo (by omega) (by omega) (by omega) (by omega)
  exact exclude (across_price k cap stop eq L h p32_e18_checked p32_e18_private cost cut)
    (by rw [p32_e18_upper]; decide) paid

end Erdos151.Order67.Master
