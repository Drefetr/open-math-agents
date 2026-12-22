import Order67ThirteenHighTwelveWordScreen
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-! Every simple two-vertex core has one of the two exact word encodings. -/
namespace Erdos151.Order67.RankTwelveSupport
open SimpleGraph RankTwelveWord
open scoped Classical

theorem two_core_word_encoding (B : SimpleGraph (Fin 2)) :
    ∃ d : Nat, d ≤ 1 ∧ (d = 1 ↔ B.Adj 0 1) ∧
      ∀ i j : Fin 2, (row #[2*d,d] i).testBit j = true ↔ B.Adj i j := by
  by_cases h : B.Adj 0 1
  · refine ⟨1,by omega,by simp [h],?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [row, h, B.irrefl, B.adj_comm] <;> decide
  · refine ⟨0,by omega,by simp [h],?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [row, h, B.irrefl, B.adj_comm] <;> decide

#print axioms two_core_word_encoding
end Erdos151.Order67.RankTwelveSupport
