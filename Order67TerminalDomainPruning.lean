import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-! Sound iteration of the pairwise compatibility filter on terminal rows. -/

namespace Erdos151.Order67

open Finset

variable {Source Row : Type*} [Fintype Source] [DecidableEq Source]

/-- Keep a row if each other source has a compatible row in its current domain. -/
def supportedTerminalRows (compatible : Source → Row → Source → Row → Bool)
    (domains : Source → Finset Row) (i : Source) : Finset Row :=
  (domains i).filter fun r =>
    ∀ j ∈ univ.erase i, ∃ s ∈ domains j, compatible i r j s = true

/-- All actual rows survive one pass through the pairwise filter. -/
theorem actual_row_mem_supported_terminal_rows
    (compatible : Source → Row → Source → Row → Bool)
    (domains : Source → Finset Row) (actual : Source → Row)
    (hActual : ∀ i, actual i ∈ domains i)
    (hCompatible : ∀ i j, i ≠ j → compatible i (actual i) j (actual j) = true)
    (i : Source) : actual i ∈ supportedTerminalRows compatible domains i := by
  apply mem_filter.mpr
  refine ⟨hActual i, ?_⟩
  intro j hj
  exact ⟨actual j, hActual j, hCompatible i j (mem_erase.mp hj).1.symm⟩

/-- Apply the simultaneous filter a specified number of times. -/
def terminalRowsAfterPruning (compatible : Source → Row → Source → Row → Bool) :
    Nat → (Source → Finset Row) → Source → Finset Row
  | 0, domains => domains
  | passes + 1, domains =>
    supportedTerminalRows compatible (terminalRowsAfterPruning compatible passes domains)

/-- Deleting unsupported rows preserves every compatible family, through
any number of passes and without a convergence assumption. -/
theorem actual_row_mem_terminal_rows_after_pruning
    (compatible : Source → Row → Source → Row → Bool)
    (domains : Source → Finset Row) (actual : Source → Row)
    (hActual : ∀ i, actual i ∈ domains i)
    (hCompatible : ∀ i j, i ≠ j → compatible i (actual i) j (actual j) = true)
    (passes : Nat) :
    ∀ i, actual i ∈ terminalRowsAfterPruning compatible passes domains i := by
  induction passes with
  | zero => exact hActual
  | succ passes ih =>
    exact actual_row_mem_supported_terminal_rows compatible _ actual ih hCompatible

end Erdos151.Order67
