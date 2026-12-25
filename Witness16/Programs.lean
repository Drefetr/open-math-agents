import Witness16.Shift
import Witness16.Bank

/-! Each plan excludes a configuration in which all of its named
positions are light. Invalid indices fail the check. -/

namespace Erdos151.Witness16

abbrev Query := List (Nat × Nat)

structure Program where
  rows : List Nat
  clauses : List Query

def number (n : Nat) (p : Nat × Nat) : Option (Cell n) :=
  if h : p.1 < n ∧ p.2 < n then some (⟨p.1,h.1⟩,⟨p.2,h.2⟩) else none

def checkQuery (r : List Nat) (query : Query) :=
  match query.mapM (number r.length) with
  | some plan => wins moves r plan
  | none => false

def Program.valid (p : Program) := p.clauses.all (checkQuery p.rows)

def Query.sites (q : Query) : List Nat := q.flatMap fun p => [p.1,p.2]

def clausesOn (ps : List Program) (r : List Nat) :=
  ((ps.filter fun p => p.rows == r).flatMap Program.clauses).map Query.sites

end Erdos151.Witness16
