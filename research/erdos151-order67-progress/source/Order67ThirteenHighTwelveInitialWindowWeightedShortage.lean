import Order67ThirteenHighTwelveInitialWindowShortage

/-! Selected degree four costs two units; degrees two and three cost one. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open scoped Classical

def selectedDegreeWeight (d : Nat) : Nat :=
  if 4 ≤ d then 2 else if 2 ≤ d then 1 else 0

theorem initial_window_weighted_shortage (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj]
    (S : Finset (Fin 13)) (hWin : MaxWindowOn F (initialSelectedCap F S) S) :
    (∑ i ∈ S, selectedDegreeWeight (contacts F univ i)) +
      (∑ i ∈ univ \ S, (2 - contacts F S i)) ≤ 2 := by
  have hCost (i : Fin 13) (hi : i ∈ S) :
      selectedDegreeWeight (contacts F univ i) ≤
        7 - (initialSelectedCap F S i - contacts F univ i) := by
    unfold selectedDegreeWeight
    split_ifs with h4 h2
    · unfold initialSelectedCap
      rw [if_pos hi]
      unfold initialCap
      split_ifs <;> omega
    · unfold initialSelectedCap
      rw [if_pos hi]
      unfold initialCap
      split_ifs <;> omega
    · omega
  have hs := sum_le_sum hCost
  have hBudget := hWin.2.2
  omega

#print axioms initial_window_weighted_shortage
end Erdos151.Order67.RankTwelveSupport
