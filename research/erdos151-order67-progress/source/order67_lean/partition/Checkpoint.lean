import order67_lean.partition.Pilot
import order67_lean.partition.H37

namespace Erdos151.Order67.Partition

/-- Remove the first phase, omitting precisely the empty residuals. -/
def nextRow (w : Row) : Option Row :=
  match w.phases with
  | [] => none
  | p :: ps =>
    if p.after == 0 then none else some ⟨⟨w.input.key,p.after⟩,ps,w.rest⟩

def advance (t : Table) : Table := t.filterMap nextRow

theorem nextRow_sound {w v : Row} (ok : w.check = true) (eq : nextRow w = some v) :
    v.check = true ∧ ∃ cs, chain w.input.key w.input.mask cs v.input.mask = true ∧
      v.input.key = w.input.key ∧ w.cuts = cs ++ v.cuts := by
  cases h : w.phases with
  | nil => simp [nextRow, h] at eq
  | cons p ps =>
    simp only [nextRow,h] at eq
    split at eq
    next => contradiction
    next z =>
      cases eq
      simp only [Row.check, h, replay, Bool.and_eq_true] at ok
      exact ⟨by simp [Row.check, show p.after ≠ 0 by simpa using z, ok.2.2],
        p.cuts,ok.2.1,rfl,by simp [Row.cuts,h]⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem H37.transfer_eq : advance H37.table = Transfer.table := by
  rfl

end Erdos151.Order67.Partition
