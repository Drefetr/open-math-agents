import Candidates

/-!
Standalone draft for the outside-support argument of Obstruction.md.
Here k = C - 3. The hypotheses on actual tops are the two explicit
witness families of the construction. No numerical endpoint uses this file.
-/

namespace Erdos151.RamseyRelative.Components
open Erdos151.RamseyRelative.DegreeThree

variable {α : Type} {J : α → α → Prop} {m : (α → Prop) → Nat}
    {P Z Q L Y V K : α → Prop} {k : Nat}

abbrev BothRows (Y V : α → Prop) (x : α) : Prop := Y x ∨ V x

/-- An odd walk wholly on Q, allowing repetitions. -/
inductive OddOn (J : α → α → Prop) (Q : α → Prop) : α → α → Prop where
  | edge {a b : α} : Q a → Q b → J a b → OddOn J Q a b
  | step {a b c d : α} :
      OddOn J Q a b → Q c → Q d → J b c → J c d → OddOn J Q a d

def Excluded (J : α → α → Prop) (Q : α → Prop) (x : α) : Prop :=
  ∃ a b, OddOn J Q a b ∧ J x a ∧ J x b

theorem odd_colours (cov : Inside Q (BothRows Y V))
    (yi : Independent J Y) (vi : Independent J V)
    {a b : α} (path : OddOn J Q a b) :
    (Y a ∧ V b) ∨ (V a ∧ Y b) := by
  induction path with
  | @edge a b qa qb e =>
    rcases cov a qa with ya | va
    · rcases cov b qb with yb | vb
      · exact False.elim (yi a b ya yb e)
      · exact Or.inl ⟨ya, vb⟩
    · rcases cov b qb with yb | vb
      · exact Or.inr ⟨va, yb⟩
      · exact False.elim (vi a b va vb e)
  | @step a b c d _ qc qd bc cd ih =>
    rcases ih with ⟨ya, vb⟩ | ⟨va, yb⟩
    · have yc : Y c := (cov c qc).resolve_right (fun vc => vi b c vb vc bc)
      have vd : V d := (cov d qd).resolve_left (fun yd => yi c d yc yd cd)
      exact Or.inl ⟨ya, vd⟩
    · have vc : V c := (cov c qc).resolve_left (fun yc => yi b c yb yc bc)
      have yd : Y d := (cov d qd).resolve_right (fun vd => vi c d vc vd cd)
      exact Or.inr ⟨va, yd⟩

theorem blocked_points_avoided (cov : Inside Q (BothRows Y V))
    (yi : Independent J Y) (vi : Independent J V) :
    Apart (BothRows Y V) (Excluded J Q) := by
  intro x hx bad
  obtain ⟨a, b, path, xa, xb⟩ := bad
  rcases odd_colours cov yi vi path with ⟨ya, vb⟩ | ⟨va, yb⟩
  · exact hx.elim (fun yx => yi x a yx ya xa) (fun vx => vi x b vx vb xb)
  · exact hx.elim (fun yx => yi x b yx yb xb) (fun vx => vi x a vx va xa)

/-- Every top witness for x has only x and possibly forbidden points
    in its projection to Z. -/
def Witnesses (J : α → α → Prop) (m : (α → Prop) → Nat)
    (r : Nat) (P Z S bad : α → Prop) : Prop :=
  ∀ x, S x → ∃ I, Inside I P ∧ Independent J I ∧ m I = r ∧
    ∀ i, I i → Z i → i = x ∨ bad i

theorem force_points {S B R : α → Prop} {r : Nat}
    (family : Witnesses J m r P Z S B)
    (hit : Hits J m r P R) (sub : Inside R Z) (avoid : Apart R B) :
    Inside S R := by
  intro x sx
  obtain ⟨I, ip, free, card, only⟩ := family x sx
  obtain ⟨i, hi, ri⟩ := hit I ip free card
  have eq : i = x := (only i hi (sub i ri)).resolve_right (avoid i ri)
  exact eq ▸ ri

theorem lower_obstruction
    (mono : ∀ A B, Inside A B → m A ≤ m B)
    (union_le : ∀ A B, m (BothRows A B) ≤ m A + m B)
    (cap : Capped J m k Z)
    (pins : Witnesses J m (k+2) P Z Q (fun _ => False))
    (rest : Witnesses J m (k+2) P Z L (Excluded J Q))
    (size : m L = 2*k)
    (yi : Independent J Y) (vi : Independent J V)
    (yz : Inside Y Z) (vz : Inside V Z)
    (top : Hits J m (k+2) P (BothRows Y V))
    (disjoint : Apart V K) : ¬ Hits J m k Z K := by
  have sub : Inside (BothRows Y V) Z :=
    fun i hi => hi.elim (yz i) (vz i)
  have cov := force_points pins top sub (fun _ _ bad => bad)
  have forced := force_points rest top sub (blocked_points_avoided cov yi vi)
  have low := mono _ _ forced
  have high := union_le Y V
  have cy := cap Y yz yi
  have cv := cap V vz vi
  have eq : m V = k := by omega
  intro hit
  obtain ⟨i, h, q⟩ := hit V vz vi eq
  exact disjoint i h q

#print axioms lower_obstruction

end Erdos151.RamseyRelative.Components
