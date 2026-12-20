import Init

/-! Order-independent projection of Seeds.py. Only adjacency, forcing
paths and heavy masks enter the final test. Positions are zero based. -/
namespace Erdos151.Order67.PathRank

structure Group where
  rows : List Nat
  paths : List Nat
  masks : List Nat

def fee (p j : Nat) : Int :=
  if p = 3 then (if j ≤ 1 then 14 else if j = 2 then 11 else 8)
  else if (p = 2 ∨ p = 4) ∧ j = p then 8 else 0

theorem fee_range (p j : Nat) : 0 ≤ fee p j ∧ fee p j ≤ 14 := by
  unfold fee
  split <;> split <;> try split
  all_goals omega

def signed (light heavy : Bool) (p j : Nat) : Int :=
  if light then (if heavy then fee p j else 0)
  else if heavy then 0 else -fee p j

def bits (d a : Nat) := (List.finRange d).countP fun i => a.testBit i.val

def Group.part (g : Group) (m : Nat) (i : Fin g.rows.length) : Int :=
  let a := g.rows.get i
  signed (g.rows.length == 8) (m.testBit i.val)
    (bits g.rows.length a) (bits g.rows.length (a &&& m))

noncomputable def Group.charge (g : Group) (m : Nat) : Int :=
  ((List.finRange g.rows.length).map (g.part m)).sum

def Group.accept (g : Group) (m : Nat) : Bool :=
  let mask := 2 ^ g.rows.length - 1
  g.paths.all fun x => ((m ||| x) &&& mask) == mask

noncomputable def Group.check (g : Group) : Bool :=
  g.masks.all fun m => !g.accept m ||
    decide (64 - 102 * ((g.rows.length : Int) - 8) ≤ g.charge m)

theorem Group.accept_iff (g : Group) (m : Nat) :
    g.accept m = true ↔ ∀ x ∈ g.paths, ∀ i : Fin g.rows.length,
      m.testBit i.val = true ∨ x.testBit i.val = true := by
  unfold Group.accept
  rw [List.all_eq_true]
  constructor
  · intro ok x hx i
    have eq := congrArg (fun n : Nat => n.testBit i.val) (eq_of_beq (ok x hx))
    simpa [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow_sub_one,i.isLt] using eq
  · intro ok x hx
    apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases lt : i < g.rows.length
    · simpa [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow_sub_one,lt] using
        ok x hx ⟨i,lt⟩
    simp [Nat.testBit_two_pow_sub_one,lt]

theorem Group.sound {g : Group} {m : Nat} (ok : g.check = true)
    (hm : m ∈ g.masks) (ha : g.accept m = true) :
    64 - 102 * ((g.rows.length : Int) - 8) ≤ g.charge m := by
  have t := List.all_eq_true.mp ok m hm
  simpa [ha] using t

end Erdos151.Order67.PathRank
