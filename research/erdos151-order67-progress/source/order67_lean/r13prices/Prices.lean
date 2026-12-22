import order67_lean.r13prices.Membership
import order67_lean.r13prices.Family12
import order67_lean.r13prices.Family8
import order67_lean.r13prices.Family9
import order67_lean.r13prices.Family10
import order67_lean.r13prices.Family11

namespace Erdos151.Order67.R13
open Reduction Exterior41

theorem filteredRows_length : filteredRows.length = 196927 := by
  simp only [filteredRows, List.length_append, length8, length9, length10, length11, length12]

theorem rows_checked : Sound rates filteredRows :=
  (((sound8.append sound9).append sound10).append sound11).append sound12

theorem row_spec {d : Nat} {ts : List Nat} (h : (d, ts) ∈ filteredRows) :
    8 ≤ d ∧ d ≤ 12 ∧ ts.length = d ∧ ts.Pairwise (· ≤ ·) ∧
    (∀ t ∈ ts, tokenOK d t) ∧ links ts % 2 = 0 ∧
    A + C * (links ts - 3 * (d : Int)) + net rates d ts ≤ 0 :=
  rows_checked _ h

theorem prices_checked : Nonpositive (book filteredRows rates) :=
  rows_checked.nonpositive

/-- Three graph obligations remain. The numerical field is unconditional. -/
theorem inputs_of_survival {G : Host}
    (groups : ∀ Q, Witness G Q → order Q ≤ 26 → PrivateInput G Q)
    (failure : ∀ Q, Witness G Q → order Q ≤ 26 → AllCaps Q → Failure65 Q)
    (survives : Survival G filteredRows rates) :
    Inputs G (book filteredRows rates) :=
  joinInputs groups failure survives prices_checked

end Erdos151.Order67.R13
