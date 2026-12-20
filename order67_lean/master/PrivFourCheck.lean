import order67_lean.master.PrivRup

/-! Four quads at six positions. The 231 potential edges and 24
double-hit indicators fit in the positive half of a signed word.
For each base position the sum of its degree and the number of groups
with multiple hits is at most three. -/
namespace Erdos151.Order67.Master.Priv.Four

def start (j : Nat) := (j * (j-1)) / 2
def pair (a b : Nat) := start (max a b) + min a b
def flag (r x : Nat) := 231 + 6*r + x
def symbol (v x : Nat) := if v < 22 then pair v x else flag (v-22) x
def slot (r j : Nat) := 6 + 4*r + j
def grp (a : Nat) := (a-6)/4
def same (a b : Nat) := 6 ≤ a ∧ 6 ≤ b ∧ grp a = grp b
def fit (a b : Nat) := a < b ∧ (b < 6 ∨ (same a b ∧ b < 22) ∨ (22 ≤ a ∧ b < 26))
def large (I S : List Nat) := I.Nodup ∧ I.length ≤ 2 ∧ I.all (fun i => decide (i < 4)) = true ∧
  S.Nodup ∧ S.all (fun v => decide (v < 22 ∧ (6 ≤ v → grp v ∈ I))) = true ∧
  3 + I.length < S.length

instance (a b : Nat) : Decidable (same a b) := by unfold same; infer_instance
instance (a b : Nat) : Decidable (fit a b) := by unfold fit; infer_instance
instance (I S : List Nat) : Decidable (large I S) := by unfold large; infer_instance

def tested (r x : Nat) := if r < 4 then (List.range 4).map fun j => pair x (slot r j)
  else (((List.range 6).filter fun y => y != x).map (pair x)) ++ (List.range 4).map (fun i => flag i x)

structure Model (p : Nat → Bool) : Prop where
  neg : ∀ i, p (flip i) = !p i
  room : ∀ x, x < 6 → (tested 4 x).countP p ≤ 3
  double : ∀ x r, x < 6 → r < 4 →
    (p (flag r x) = true ↔ 2 ≤ (tested r x).countP p)
  tri : ∀ a b z, a < b → b < z → z < 22 → p (pair a b) = true →
    p (pair a z) = true → p (pair b z) = true → False
  apart : ∀ a b, a < b → b < 22 → same a b → p (pair a b) = false
  lex : ∀ a b, fit a b → ∀ t, t ≠ a → t ≠ b → t < 6 →
    p (symbol a t) = true → p (symbol b t) = false →
    ∃ j, j < t ∧ j ≠ a ∧ j ≠ b ∧ p (symbol a j) = false ∧ p (symbol b j) = true
  alpha : ∀ I S, large I S → (∀ a ∈ S, ∀ b ∈ S, a < b → p (pair a b) = false) → False

inductive Reason
  | room (x : Nat)
  | double (x r : Nat) (sg : Bool)
  | tri (a b z : Nat)
  | apart (a b : Nat)
  | order (a b t : Nat)
  | alpha (I S : List Nat)

def legal (m : Nat) : Reason → Bool
  | .room x => decide (x < 6 ∧ 3 < (tested 4 x).countP (fun i => m.testBit (flip i)))
  | .double x r false => decide (x < 6 ∧ r < 4 ∧
      1 < (tested r x).countP (fun i => m.testBit (flip i))) && m.testBit (flag r x)
  | .double x r true => decide (x < 6 ∧ r < 4 ∧
      (tested r x).countP (fun i => !(m.testBit i)) < 2) && m.testBit (flip (flag r x))
  | .tri a b z => decide (a < b ∧ b < z ∧ z < 22) &&
      m.testBit (flip (pair a b)) && m.testBit (flip (pair a z)) && m.testBit (flip (pair b z))
  | .apart a b => decide (a < b ∧ b < 22 ∧ same a b) && m.testBit (flip (pair a b))
  | .order a b t => decide (fit a b ∧ t ≠ a ∧ t ≠ b ∧ t < 6) &&
      m.testBit (flip (symbol a t)) && m.testBit (symbol b t) &&
      (List.range t).all fun j => decide (j = a ∨ j = b) ||
        m.testBit (flip (symbol a j)) || m.testBit (symbol b j)
  | .alpha I S => decide (large I S) &&
      (S.all fun a => S.all fun b => !(decide (a < b)) || decide (same a b) || m.testBit (pair a b))

variable {p : Nat → Bool}

theorem Model.sound (d : Model p) {m : Nat} {s : Reason} (ok : legal m s = true) :
    Holds (fun i => p i = true) m := by
  apply Classical.byContradiction
  intro no
  have off (i : Nat) (hit : m.testBit i = true) : p i = false :=
    Bool.eq_false_iff.mpr fun e => no ⟨i,hit,e⟩
  have on' (i : Nat) (hit : m.testBit (flip i) = true) : p i = true := by
    have := off _ hit
    simpa [d.neg] using this
  have count (L : List Nat) : L.countP (fun i => m.testBit (flip i)) ≤ L.countP p :=
    List.countP_mono_left fun i _ hi => on' i hi
  cases s with
  | room x =>
    simp only [legal,decide_eq_true_eq] at ok
    have := count (tested 4 x)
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
  | apart a b =>
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at ok
    have := on' _ ok.2
    rw [d.apart _ _ ok.1.1 ok.1.2.1 ok.1.2.2] at this
    contradiction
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
      exact d.apart a b lt q.1 h
    · exact off _ h

theorem refute {f : Nat → Nat} {steps : Nat → List Nat} {input : Nat → Reason} {lo n : Nat}
    (d : Model p) (all : interval (fun i => legal (f i) (input i)) 0 lo = true)
    (run : interval (fun i => trace f i (f i) (steps i)) lo (n+1) = true)
    (stop : f n = 0) : False := by
  refine derived (steps := steps) (lo := lo) (fun i hi => by change p i = true at hi; simp [d.neg,hi]) ?_ ?_ stop
  · intro i hi
    exact d.sound (List.all_eq_true.mp all i (List.mem_range'_1.mpr (by omega)))
  · intro i hi it
    exact List.all_eq_true.mp run i (List.mem_range'_1.mpr (by omega))

end Erdos151.Order67.Master.Priv.Four
