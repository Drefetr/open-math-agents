import order67_lean.master.PrivSixRup

/-! Six quads over a five-point base. In addition to the actual edges,
use the enlarged relation on the tests involving three groups. Every
such extra edge must avoid every actual common neighbour. -/
namespace Erdos151.Order67.Master.Priv.Six

def start (j : Nat) := (j * (j-1)) / 2
def pair (a b : Nat) := start (max a b) + min a b
def extra (a b : Nat) := 436 + pair a b
def visible (I : List Nat) (a b : Nat) :=
  if I.length ≤ 2 ∨ a < 5 ∨ b < 5 then pair a b else extra a b
def flag (r x : Nat) := 406 + 5*r + x
def symbol (v x : Nat) := if v < 29 then pair v x else flag (v-29) x
def slot (r j : Nat) := 5 + 4*r + j
def grp (a : Nat) := (a-5)/4
def same (a b : Nat) := 5 ≤ a ∧ 5 ≤ b ∧ grp a = grp b
def fit (a b : Nat) := a < b ∧ (b < 5 ∨ (same a b ∧ b < 29) ∨ (29 ≤ a ∧ b < 35))
def large (I S : List Nat) := I.Nodup ∧ I.length ≤ 3 ∧ I.all (fun i => decide (i < 6)) = true ∧
  S.Nodup ∧ S.all (fun v => decide (v < 29 ∧ (5 ≤ v → grp v ∈ I))) = true ∧
  3 + I.length < S.length

instance (a b : Nat) : Decidable (same a b) := by unfold same; infer_instance
instance (a b : Nat) : Decidable (fit a b) := by unfold fit; infer_instance
instance (I S : List Nat) : Decidable (large I S) := by unfold large; infer_instance

def tested (r x : Nat) := if r < 6 then (List.range 4).map fun j => pair x (slot r j)
  else (((List.range 5).filter fun y => y != x).map (pair x)) ++ (List.range 6).map (fun i => flag i x)

structure Model (p : Nat → Bool) : Prop where
  neg : ∀ i, p (opp i) = !p i
  room : ∀ x, x < 5 → (tested 6 x).countP p ≤ 3
  double : ∀ x r, x < 5 → r < 6 →
    (p (flag r x) = true ↔ 2 ≤ (tested r x).countP p)
  tri : ∀ a b z, a < b → b < z → z < 29 → p (pair a b) = true →
    p (pair a z) = true → p (pair b z) = true → False
  avoid : ∀ a b z, 5 ≤ a → a < b → b < 29 → z < 29 → z ≠ a → z ≠ b →
    p (extra a b) = true → p (pair a z) = true → p (pair b z) = true → False
  apart : ∀ I a b, a < b → b < 29 → same a b → p (visible I a b) = false
  lex : ∀ a b, fit a b → ∀ t, t ≠ a → t ≠ b → t < 5 →
    p (symbol a t) = true → p (symbol b t) = false →
    ∃ j, j < t ∧ j ≠ a ∧ j ≠ b ∧ p (symbol a j) = false ∧ p (symbol b j) = true
  alpha : ∀ I S, large I S → (∀ a ∈ S, ∀ b ∈ S, a < b → p (visible I a b) = false) → False

inductive Reason
  | room (x : Nat)
  | double (x r : Nat) (sg : Bool)
  | tri (a b z : Nat)
  | avoid (a b z : Nat)
  | order (a b t : Nat)
  | alpha (I S : List Nat)

def legal (m : Nat) : Reason → Bool
  | .room x => decide (x < 5 ∧ 3 < (tested 6 x).countP (fun i => m.testBit (opp i)))
  | .double x r false => decide (x < 5 ∧ r < 6 ∧
      1 < (tested r x).countP (fun i => m.testBit (opp i))) && m.testBit (flag r x)
  | .double x r true => decide (x < 5 ∧ r < 6 ∧
      (tested r x).countP (fun i => !(m.testBit i)) < 2) && m.testBit (opp (flag r x))
  | .tri a b z => decide (a < b ∧ b < z ∧ z < 29) &&
      m.testBit (opp (pair a b)) && m.testBit (opp (pair a z)) && m.testBit (opp (pair b z))
  | .avoid a b z => decide (5 ≤ a ∧ a < b ∧ b < 29 ∧ z < 29 ∧ z ≠ a ∧ z ≠ b) &&
      m.testBit (opp (extra a b)) && m.testBit (opp (pair a z)) && m.testBit (opp (pair b z))
  | .order a b t => decide (fit a b ∧ t ≠ a ∧ t ≠ b ∧ t < 5) &&
      m.testBit (opp (symbol a t)) && m.testBit (symbol b t) &&
      (List.range t).all fun j => decide (j = a ∨ j = b) ||
        m.testBit (opp (symbol a j)) || m.testBit (symbol b j)
  | .alpha I S => decide (large I S) &&
      (S.all fun a => S.all fun b => !(decide (a < b)) || decide (same a b) || m.testBit (visible I a b))

variable {p : Nat → Bool}

theorem Model.sound (d : Model p) {m : Nat} {s : Reason} (ok : legal m s = true) :
    Holds (fun i => p i = true) m := by
  apply Classical.byContradiction
  intro no
  have off (i : Nat) (hit : m.testBit i = true) : p i = false :=
    Bool.eq_false_iff.mpr fun e => no ⟨i,hit,e⟩
  have on' (i : Nat) (hit : m.testBit (opp i) = true) : p i = true := by
    have := off _ hit
    simpa [d.neg] using this
  have count (L : List Nat) : L.countP (fun i => m.testBit (opp i)) ≤ L.countP p :=
    List.countP_mono_left fun i _ hi => on' i hi
  cases s with
  | room x =>
    simp only [legal,decide_eq_true_eq] at ok
    have := count (tested 6 x)
    have := d.room x ok.1
    omega
  | double x r sg =>
    cases sg
    · simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at ok
      have h := (d.double x r ok.1.1 ok.1.2.1).mpr (Nat.le_trans ok.1.2.2 (count _))
      rw [off _ ok.2] at h
      contradiction
    · simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at ok
      have h := (d.double x r ok.1.1 ok.1.2.1).mp (on' _ ok.2)
      have u : (tested r x).countP p ≤ (tested r x).countP (fun v => !(m.testBit v)) := by
        apply List.countP_mono_left
        intro v _ hi
        cases e : m.testBit v
        · rfl
        · simp [off _ e] at hi
      omega
  | tri a b z =>
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨a,b,z⟩,i⟩,j⟩,l⟩ := ok
    exact d.tri _ _ _ a b z (on' _ i) (on' _ j) (on' _ l)
  | avoid a b z =>
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨a,b,z,u,v,w⟩,i⟩,j⟩,l⟩ := ok
    exact d.avoid _ _ _ a b z u v w (on' _ i) (on' _ j) (on' _ l)
  | order a b t =>
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true] at ok
    obtain ⟨⟨⟨⟨ab,na,nb,lt⟩,h⟩,l⟩,more⟩ := ok
    obtain ⟨j,jl,ja,jb,low,high⟩ := d.lex a b ab t na nb lt (on' _ h) (off _ l)
    rcases more j (List.mem_range.mpr jl) with ((e|e)|e)|e
    · exact ja e
    · exact jb e
    · simp [on' _ e] at low
    · simp [off _ e] at high
  | alpha I S =>
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,
      Bool.not_eq_true',decide_eq_false_iff_not] at ok
    apply d.alpha I S ok.1
    intro a ha b hb lt
    rcases ok.2 a ha b hb with (h|h)|h
    · exact (h lt).elim
    · have q := of_decide_eq_true (List.all_eq_true.mp ok.1.2.2.2.2.1 b hb)
      exact d.apart I a b lt q.1 h
    · exact off _ h

end Erdos151.Order67.Master.Priv.Six
