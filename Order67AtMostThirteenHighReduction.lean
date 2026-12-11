import Order67AtMostTwelveHigh
import Order67ThirteenHighNineUnconditional
import Order67ThirteenHighThirteenUnconditional

/-! Reduction of the order-67 cutoff to the remaining three ranks in the original graph. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem safe_fourteen_at_thirteen_cutoff_of_rank_exclusions
    (exclude : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
      highCount G = 13 → (∀ S, Safe G S → S.card ≤ 13) →
      ∀ k ∈ ({10, 11, 12, 13} : Finset ℕ), G.indepNum = k → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    ∃ S, 14 ≤ S.card ∧ Safe G S := by
  by_cases hTwelve : highCount G ≤ 12
  · exact safe_fourteen_of_at_most_twelve_highs hG hTwelve
  have hExact : highCount G = 13 := by omega
  by_contra hNoSafe
  have hNo14 (S : Finset (Fin 67)) (hS : Safe G S) : S.card ≤ 13 := by
    by_contra! hLarge
    exact hNoSafe ⟨S, by omega, hS⟩
  have hLower := indepNum_ge_nine_of_no_safe_fourteen hG hNo14
  have hUpper := indepNum_le_thirteen_of_no_safe_fourteen hNoSafe
  by_cases hNine : G.indepNum = 9
  · exact hNoSafe (safe_fourteen_of_thirteen_highs_of_independence_nine hG hExact hNine)
  have hRank : G.indepNum ∈ ({10, 11, 12, 13} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]
    omega
  exact exclude G hG hExact hNo14 _ hRank rfl

open Classical in
theorem transversal_at_thirteen_cutoff_of_rank_exclusions
    (exclude : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
      highCount G = 13 → (∀ S, Safe G S → S.card ≤ 13) →
      ∀ k ∈ ({10, 11, 12, 13} : Finset ℕ), G.indepNum = k → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_at_thirteen_cutoff_of_rank_exclusions exclude hG hHigh)

#print axioms safe_fourteen_at_thirteen_cutoff_of_rank_exclusions
#print axioms transversal_at_thirteen_cutoff_of_rank_exclusions

open Classical in
theorem safe_fourteen_at_thirteen_cutoff_of_middle_rank_exclusions
    (exclude : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
      highCount G = 13 → (∀ S, Safe G S → S.card ≤ 13) →
      ∀ k ∈ ({10, 11, 12} : Finset ℕ), G.indepNum = k → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    ∃ S, 14 ≤ S.card ∧ Safe G S := by
  apply safe_fourteen_at_thirteen_cutoff_of_rank_exclusions _ hG hHigh
  intro F hF hExact hNo14 k hk hAlpha
  by_cases hTop : k = 13
  · exact thirteen_high_independence_thirteen_impossible hF hExact hNo14 (hAlpha.trans hTop)
  · apply exclude F hF hExact hNo14 k _ hAlpha
    simpa [hTop] using hk

open Classical in
theorem transversal_at_thirteen_cutoff_of_middle_rank_exclusions
    (exclude : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
      highCount G = 13 → (∀ S, Safe G S → S.card ≤ 13) →
      ∀ k ∈ ({10, 11, 12} : Finset ℕ), G.indepNum = k → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_at_thirteen_cutoff_of_middle_rank_exclusions exclude hG hHigh)

#print axioms safe_fourteen_at_thirteen_cutoff_of_middle_rank_exclusions
#print axioms transversal_at_thirteen_cutoff_of_middle_rank_exclusions

end Erdos151.Order67
