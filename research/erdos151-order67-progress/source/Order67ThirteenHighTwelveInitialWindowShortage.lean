import Order67ThirteenHighTwelveInitialWindowPruning

/-! Each selected vertex with at least two contacts spends one shortage unit. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open scoped Classical

theorem initial_window_special_shortage (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj]
    (S : Finset (Fin 13)) (hWin : MaxWindowOn F (initialSelectedCap F S) S) :
    (S.filter (fun i => 2 ≤ contacts F univ i)).card +
      (∑ i ∈ univ \ S, (2 - contacts F S i)) ≤ 2 := by
  have hCost (i : Fin 13) (hi : i ∈ S) :
      (if 2 ≤ contacts F univ i then 1 else 0) ≤
        7 - (initialSelectedCap F S i - contacts F univ i) := by
    by_cases hd : 2 ≤ contacts F univ i
    · simp only [hd, if_true]
      unfold initialSelectedCap
      rw [if_pos hi]
      unfold initialCap
      split_ifs <;> omega
    · simp [hd]
  have hs := sum_le_sum hCost
  have hsum : (∑ i ∈ S, if 2 ≤ contacts F univ i then 1 else 0) =
      (S.filter (fun i => 2 ≤ contacts F univ i)).card := by
    rw [← sum_filter]
    simp
  rw [hsum] at hs
  have hBudget := hWin.2.2
  omega

#print axioms initial_window_special_shortage
end Erdos151.Order67.RankTwelveSupport
