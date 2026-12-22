import order67_lean.master.PrivRup

/-! Local constraints for a seventeen-point layout, with zero denoting
the common missed set and labels one through three denoting the masks.
Only the actual comparison is used. -/
namespace Erdos151.Order67.Master.Priv.Lay

def raw (i j : Nat) := 16 * min i j + (max i j - 1)
def near (i : Nat) := ((List.range 17).filter (fun j => j != i)).map (raw i)
def Same (c : Nat → Nat) (a b : Nat) := c a = c b ∧ c a ≠ 0
def Align (c : Nat → Nat) (a b : Nat) := a < b ∧ b < 17 ∧ c a = c b
def Other (c : Nat → Nat) (a b t : Nat) := t ≠ a ∧ t ≠ b ∧ ¬ Same c a t
def Large (c : Nat → Nat) (k : Nat) (S : List Nat) :=
  S.Nodup ∧ S.all (fun i => decide (i < 17)) = true ∧
    (5 < S.length ∨ ((if k = 0 then 3 else 4) < S.length ∧
      S.all (fun i => decide (c i = 0 ∨ c i = k)) = true))

instance (c) (a b : Nat) : Decidable (Same c a b) := by unfold Same; infer_instance
instance (c) (a b : Nat) : Decidable (Align c a b) := by unfold Align; infer_instance
instance (c) (a b t : Nat) : Decidable (Other c a b t) := by unfold Other; infer_instance
instance (c) (k : Nat) (S : List Nat) : Decidable (Large c k S) := by unfold Large; infer_instance

structure Model (p : Nat → Bool) (c : Nat → Nat) : Prop where
  neg : ∀ i, p (flip i) = !p i
  counts : ∀ i, i < 17 → c i = 0 → (near i).countP p = 5
  tri : ∀ a b z, a < b → b < z → z < 17 → p (raw a b) = true →
    p (raw a z) = true → p (raw b z) = true → False
  apart : ∀ a b, Align c a b → c a ≠ 0 → p (raw a b) = false
  lex : ∀ a b, Align c a b → ∀ t, Other c a b t → t < 17 →
    p (raw a t) = true → p (raw b t) = false →
    ∃ j, j < t ∧ Other c a b j ∧ p (raw a j) = false ∧ p (raw b j) = true
  alpha : ∀ k S, Large c k S →
    (∀ a ∈ S, ∀ b ∈ S, a < b → p (raw a b) = false) → False

inductive Reason
  | degree (i : Nat) (sg : Bool)
  | tri (a b z : Nat)
  | apart (a b : Nat)
  | order (a b t : Nat)
  | alpha (k : Nat) (S : List Nat)

def legal (c : Nat → Nat) (m : Nat) : Reason → Bool
  | .degree i false => decide (i < 17 ∧ c i = 0 ∧
      (near i).countP (fun v => !(m.testBit v)) < 5)
  | .degree i true => decide (i < 17 ∧ c i = 0 ∧
      5 < (near i).countP (fun v => m.testBit (flip v)))
  | .tri a b z => decide (a < b ∧ b < z ∧ z < 17) &&
      m.testBit (flip (raw a b)) && m.testBit (flip (raw a z)) && m.testBit (flip (raw b z))
  | .apart a b => decide (Align c a b ∧ c a ≠ 0) && m.testBit (flip (raw a b))
  | .order a b t => decide (Align c a b ∧ Other c a b t ∧ t < 17) &&
      m.testBit (flip (raw a t)) && m.testBit (raw b t) &&
      (List.range t).all fun j => !(decide (Other c a b j)) ||
        m.testBit (flip (raw a j)) || m.testBit (raw b j)
  | .alpha k S => decide (Large c k S) &&
      (S.all fun a => S.all fun b => !(decide (a < b)) || decide (Same c a b) || m.testBit (raw a b))

variable {p : Nat → Bool} {c : Nat → Nat}

theorem Model.sound (d : Model p c) {m : Nat} {s : Reason} (ok : legal c m s = true) :
    Holds (fun i => p i = true) m := by
  apply Classical.byContradiction
  intro no
  have off (i : Nat) (hit : m.testBit i = true) : p i = false :=
    Bool.eq_false_iff.mpr fun e => no ⟨i,hit,e⟩
  have on' (i : Nat) (hit : m.testBit (flip i) = true) : p i = true := by
    have := off _ hit
    simpa [d.neg] using this
  cases s with
  | degree i sign =>
    cases sign
    · simp only [legal,decide_eq_true_eq] at ok
      have u : (near i).countP p ≤ (near i).countP (fun v => !(m.testBit v)) := by
        apply List.countP_mono_left
        intro v _ hi
        cases h : m.testBit v
        · rfl
        · simp [off _ h] at hi
      have := d.counts i ok.1 ok.2.1
      omega
    · simp only [legal,decide_eq_true_eq] at ok
      have u : (near i).countP (fun v => m.testBit (flip v)) ≤ (near i).countP p :=
        List.countP_mono_left fun v _ hi => on' v hi
      have := d.counts i ok.1 ok.2.1
      omega
  | tri a b z =>
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨a,b,z⟩,i⟩,j⟩,l⟩ := ok
    exact d.tri _ _ _ a b z (on' _ i) (on' _ j) (on' _ l)
  | apart a b =>
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at ok
    have := on' _ ok.2
    simp [d.apart _ _ ok.1.1 ok.1.2] at this
  | order a b t =>
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,
      Bool.not_eq_true',decide_eq_false_iff_not] at ok
    obtain ⟨⟨⟨⟨fit,tt,lt⟩,h⟩,l⟩,more⟩ := ok
    obtain ⟨j,jl,diff,low,high⟩ := d.lex a b fit t tt lt (on' _ h) (off _ l)
    rcases more j (List.mem_range.mpr jl) with (t|t)|t
    · exact t diff
    · simp [on' _ t] at low
    · simp [off _ t] at high
  | alpha k S =>
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,
      Bool.not_eq_true',decide_eq_false_iff_not] at ok
    apply d.alpha k S ok.1
    intro a ha b hb lt
    rcases ok.2 a ha b hb with (h|h)|h
    · exact (h lt).elim
    · have fit : Align c a b := ⟨lt,of_decide_eq_true
        (List.all_eq_true.mp ok.1.2.1 b hb),h.1⟩
      exact d.apart a b fit h.2
    · exact off _ h

theorem refute {f : Nat → Nat} {steps : Nat → List Nat} {input : Nat → Reason} {lo n : Nat}
    (d : Model p c) (all : interval (fun i => legal c (f i) (input i)) 0 lo = true)
    (run : interval (fun i => trace f i (f i) (steps i)) lo (n+1) = true)
    (stop : f n = 0) : False := by
  refine derived (steps := steps) (lo := lo) (fun i hi => by change p i = true at hi; simp [d.neg,hi]) ?_ ?_ stop
  · intro i hi
    exact d.sound (List.all_eq_true.mp all i (List.mem_range'_1.mpr (by omega)))
  · intro i hi it
    exact List.all_eq_true.mp run i (List.mem_range'_1.mpr (by omega))

def blocks (u a b i : Nat) := if i < u then 0 else if i < u+a then 1 else if i < u+a+b then 2 else 3

end Erdos151.Order67.Master.Priv.Lay
