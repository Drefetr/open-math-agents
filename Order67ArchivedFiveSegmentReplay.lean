import Order67SequentialLRAT
import Std.Tactic.BVDecide.LRAT.Parser
import order67_one_isolate_h5_pilot.RupReplay

/-! Exact 730-clause archived case db7d73212, with kernel RUP replay. -/

namespace Erdos151.Order67.ArchivedFiveSegmentReplay

open Std.Sat Std.Tactic.BVDecide.LRAT

private abbrev Clause := CNF.Clause Nat
abbrev DB := List (Nat × Clause)

private def flip (l : Literal Nat) : Literal Nat := (l.1, !l.2)

private def holds (a : Nat → Bool) (l : Literal Nat) : Prop := a l.1 = l.2

private theorem flip_holds (a : Nat → Bool) (l : Literal Nat) :
    holds a (flip l) ↔ ¬ holds a l := by
  rcases l with ⟨n, b⟩
  cases b <;> cases ha : a n <;> simp [holds, flip, ha]

private theorem clause_sat {a : Nat → Bool} {c : Clause} :
    c.eval a = true ↔ ∃ l ∈ c, holds a l := by
  simp [CNF.Clause.eval, List.any_eq_true, holds]

private def knownSat (a : Nat → Bool) (known : List (Literal Nat)) : Prop :=
  ∀ l ∈ known, holds a l

def dbSat (a : Nat → Bool) (db : DB) : Prop :=
  ∀ p ∈ db, p.2.eval a = true

private def remaining (known : List (Literal Nat)) (clause : Clause) : Clause :=
  clause.filter fun l => decide (flip l ∉ known)

private theorem remaining_sat {a : Nat → Bool} {known : List (Literal Nat)}
    {clause : Clause} (hk : knownSat a known) (hc : clause.eval a = true) :
    ∃ l ∈ remaining known clause, holds a l := by
  obtain ⟨l, hl, hv⟩ := clause_sat.mp hc
  refine ⟨l, List.mem_filter.mpr ⟨hl, ?_⟩, hv⟩
  exact decide_eq_true (fun h => (flip_holds a l).mp (hk _ h) hv)

private def lookup (db : DB) (i : Nat) : Option (Nat × Clause) :=
  db.find? fun entry => entry.1 == i

private def propagate (db : DB) (known : List (Literal Nat)) : List Nat → Bool
  | [] => false
  | i :: hints =>
    match lookup db i with
    | none => false
    | some entry =>
      match remaining known entry.2 with
      | [] => true
      | [l] => propagate db (l :: known) hints
      | _ => false

private theorem propagate_false {a : Nat → Bool} {db : DB} (hd : dbSat a db)
    (hints : List Nat) (known : List (Literal Nat)) (hk : knownSat a known) :
    propagate db known hints = false := by
  induction hints generalizing known with
  | nil => rfl
  | cons i hints ih =>
    cases he : lookup db i with
    | none => simp [propagate, he]
    | some entry =>
      have heSat := hd entry (List.mem_of_find?_eq_some he)
      obtain ⟨l, hl, hVal⟩ := remaining_sat hk heSat
      cases rem : remaining known entry.2 with
      | nil => simp [rem] at hl
      | cons next tail =>
        cases tail with
        | nil =>
          have hEq : l = next := by simpa [rem] using hl
          have hNext : knownSat a (next :: known) := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact hEq ▸ hVal
            · exact hk p hp
          simpa only [propagate, he, rem] using ih (next :: known) hNext
        | cons p tail => simp [propagate, he, rem]

def rup (db : DB) (clause : Clause) (hints : Array Nat) : Bool :=
  propagate db (clause.map flip) hints.toList

private theorem rup_sat {a : Nat → Bool} {db : DB} {clause : Clause} {hints : Array Nat}
    (hd : dbSat a db) (hr : rup db clause hints = true) : clause.eval a = true := by
  cases hc : clause.eval a with
  | true => rfl
  | false =>
    have hk : knownSat a (clause.map flip) := by
      intro l hl
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
      apply (flip_holds a p).mpr
      intro hv
      exact Bool.noConfusion (hc.symm.trans (clause_sat.mpr ⟨p, hp, hv⟩))
    exact Bool.noConfusion ((propagate_false hd hints.toList (clause.map flip) hk).symm.trans hr)

private def signedClause (c : Array Int) : Clause :=
  c.toList.map fun l => (l.natAbs, decide (0 < l))

private def remainingDB (db : DB) (ids : Array Nat) : DB :=
  db.filter fun p => !ids.contains p.1

private def replay (db : DB) : List IntAction → Bool
  | [] => false
  | .del ids :: actions => replay (remainingDB db ids) actions
  | .addRup id c hints :: actions =>
    let clause := signedClause c
    if rup db clause hints then replay ((id, clause) :: db) actions else false
  | .addEmpty _ hints :: _ => rup db [] hints
  | .addRat .. :: _ => false

private theorem replay_false {a : Nat → Bool} (actions : List IntAction) (db : DB)
    (hd : dbSat a db) : replay db actions = false := by
  induction actions generalizing db with
  | nil => rfl
  | cons action actions ih =>
    cases action with
    | del ids =>
      exact ih (remainingDB db ids) (fun p hp => hd p (List.mem_filter.mp hp).1)
    | addRup id c hints =>
      cases h : rup db (signedClause c) hints with
      | false => simp [replay, h]
      | true =>
        have hd' : dbSat a ((id, signedClause c) :: db) := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact rup_sat hd h
          · exact hd p hp
        simpa only [replay, h, if_true] using ih ((id, signedClause c) :: db) hd'
    | addEmpty id hints =>
      cases h : rup db [] hints with
      | false => exact h
      | true =>
        have hFalse := rup_sat hd h
        simp at hFalse
    | addRat => rfl

def initialDB (f : CNF Nat) : DB :=
  (f.clauses.toList.zipIdx 1).map fun (c, id) => (id, c)

/-- Replay the archived numbered actions against the positive DIMACS IDs. -/
def check (f : CNF Nat) (trace : Array IntAction) : Bool :=
  replay (initialDB f) trace.toList

/-- Each RUP addition follows from the already live clauses. The empty
addition therefore rules out every total assignment of the original CNF. -/
theorem check_sound (f : CNF Nat) (trace : Array IntAction) (hCheck : check f trace = true) :
    f.Unsat := by
  intro a
  cases hv : f.eval a with
  | false => rfl
  | true =>
    have allSat := Array.all_eq_true_iff_forall_mem.mp hv
    have hd : dbSat a (initialDB f) := by
      intro p hp
      obtain ⟨⟨c, id⟩, hci, rfl⟩ := List.mem_map.mp hp
      exact allSat c (Array.mem_toList_iff.mp (List.fst_mem_of_mem_zipIdx hci))
    exact Bool.noConfusion ((replay_false trace.toList (initialDB f) hd).symm.trans hCheck)

/-- Replay only RUP additions and deletions, returning the live database. -/
def replayPrefix (db : DB) : List IntAction → Option DB
  | [] => some db
  | .del ids :: actions => replayPrefix (remainingDB db ids) actions
  | .addRup id c hints :: actions =>
    let clause := signedClause c
    if rup db clause hints then replayPrefix ((id, clause) :: db) actions else none
  | _ => none

theorem replayPrefix_sound (a : Nat → Bool) (actions : List IntAction) (db out : DB)
    (hd : dbSat a db) (h : replayPrefix db actions = some out) : dbSat a out := by
  induction actions generalizing db with
  | nil =>
    simp [replayPrefix] at h
    subst out
    exact hd
  | cons action actions ih =>
    cases action with
    | del ids =>
      apply ih (remainingDB db ids)
      · intro p hp
        exact hd p (List.mem_filter.mp hp).1
      · simpa [replayPrefix] using h
    | addRup id c hints =>
      cases hr : rup db (signedClause c) hints with
      | false => simp [replayPrefix, hr] at h
      | true =>
        apply ih ((id, signedClause c) :: db)
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact rup_sat hd hr
          · exact hd p hp
        · simpa [replayPrefix, hr] using h
    | addEmpty => simp [replayPrefix] at h
    | addRat => simp [replayPrefix] at h

theorem initial_sat (f : CNF Nat) (a : Nat → Bool) (h : f.eval a = true) :
    dbSat a (initialDB f) := by
  have allSat := Array.all_eq_true_iff_forall_mem.mp h
  intro p hp
  obtain ⟨⟨c, id⟩, hci, rfl⟩ := List.mem_map.mp hp
  exact allSat c (Array.mem_toList_iff.mp (List.fst_mem_of_mem_zipIdx hci))

theorem final_false (a : Nat → Bool) (db : DB) (h : rup db [] hints = true)
    (hd : dbSat a db) : False := by
  have hFalse := rup_sat hd h
  simp at hFalse

/-- Dropping unused original clauses preserves satisfaction. -/
def restrictIds (db : DB) (ids : List Nat) : DB :=
  db.filter fun entry => ids.contains entry.1

theorem restrictIds_sat (a : Nat → Bool) (db : DB) (ids : List Nat)
    (h : dbSat a db) : dbSat a (restrictIds db ids) := by
  intro p hp
  exact h p (List.mem_filter.mp hp).1

end Erdos151.Order67.ArchivedFiveSegmentReplay
