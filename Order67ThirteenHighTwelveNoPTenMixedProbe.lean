import Order67ThirteenHighTwelveNoPLargeMixedProbe
import Order67ThirteenHighTwelveNoPLargeGradeCaps

/-! With ten eight-spoke highs, every mixed cone gives exact crossing columns. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_ten_mixed_probe
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (hv8 : spokes G H v ≠ 8)
    (huv : G.Adj u v) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 12 ∧ (J ∩ H).card = 7 ∧
      J ∩ X = {v} ∧ (J ∩ U).card = 6 ∧ bareContacts G (J \ H) u = 5 ∧ spokes G H v = 7 ∧
      (∀ y ∈ (H \ J).erase u, (if y ∈ U then 1 else 2) ≤ bareContacts G (J ∩ H) y) := by
  intro U X
  obtain ⟨J,hJ,hJ12,hJ7,hX,hK6,hRet,_,hBudget⟩ :=
    rank_twelve_no_p_large_mixed_probe ctx hH hAlpha hP (by rw [h10]; decide) huH hu8 hvH hv8 huv
  let S := J ∩ H
  let Y := (H \ J).erase u
  let q (y : Fin 67) := 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  change U.card + 2 + (7 - spokes G H v) + bareRemainingExcess G H J u + (∑ y ∈ Y, q y) ≤ 12 at hBudget
  change U.card = 10 at h10
  rw [h10] at hBudget
  have hvSp := ctx.spokesCap v hvH
  have hv7 : spokes G H v = 7 := by omega
  have hShort : (∑ y ∈ Y, q y) = 0 := by omega
  refine ⟨J,hJ,hJ12,hJ7,hX,hK6,hRet,hv7,?_⟩
  intro y hy
  have hSum := single_le_sum (s := Y) (f := q) (fun _ _ => Nat.zero_le _) hy
  rw [hShort] at hSum
  by_cases hyU : y ∈ U
  · simp only [q,if_pos hyU] at hSum
    simp only [if_pos hyU]
    change _ ≤ bareContacts G S y
    omega
  · simp only [q,if_neg hyU,Nat.sub_zero] at hSum
    simp only [if_neg hyU]
    change _ ≤ bareContacts G S y
    omega

#print axioms rank_twelve_no_p_ten_mixed_probe
end Erdos151.Order67
