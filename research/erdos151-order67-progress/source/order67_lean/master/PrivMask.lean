import order67_lean.master.PrivRup

/-! The labelled test for the two missed vertices in the seventeen-point base.
The first ten positions exclude the missed endpoints. The first three
see p, the next three see q, and the last four see neither. Labels 10 to 13
index the masks. Diagonal variables record degree four in the twelve-set. -/
namespace Erdos151.Order67.Master.Priv
def atom (i j : Nat) : Nat := 16 * min i j + max i j
def row (i : Nat) := (List.range 10).map fun u => atom u (10+i)
def column (v : Nat) := (List.range 4).map fun i => atom v (10+i)
def neighbors (v : Nat) :=
  ((List.range 10).filter fun u => u != v).map fun u => atom v u
def full := (List.range 10).map fun i => atom i i
def pool (g : Nat) :=
  if g < 4 then row g else if g < 14 then column (g-4) else
  if g < 24 then flip (atom (g-14) (g-14)) :: neighbors (g-14) else full

def bounds (k g : Nat) : Nat × Nat :=
  if g < 4 then (if g < k then (3,3) else (4,4)) else if g < 14 then (1,2) else
  if g < 24 then (if g < 20 then (3,3) else (4,4)) else (0,2*k)

def side (v : Nat) := if v < 3 then 0 else if v < 6 then 1 else 2
def Fits (u v : Nat) : Prop := u < v ∧ v < 10 ∧ side u = side v
def Weak (p : Nat → Bool) (u v i : Nat) : Prop :=
  p (atom u (10+i)) = true → p (atom v (10+i)) = false →
    ∃ j, j < i ∧ p (atom u (10+j)) = false ∧ p (atom v (10+j)) = true

def Need (s : Nat) (S T : List Nat) : Prop :=
  S.Nodup ∧ T.Nodup ∧ S.all (fun v => decide (v < 10 ∧ (s < 2 → side v ≠ s))) = true ∧
  T.all (fun i => decide (i < 4)) = true ∧
  (4 < S.length + (if s < 2 then 1 else 0) ∨
   5 < S.length + (if s < 2 then 1 else 0) + T.length)
instance (s : Nat) (S T : List Nat) : Decidable (Need s S T) := by
  unfold Need
  infer_instance
instance (u v : Nat) : Decidable (Fits u v) := by unfold Fits; infer_instance

structure Diagram (p : Nat → Bool) (k : Nat) : Prop where
  neg : ∀ i, p (flip i) = !p i
  counts : ∀ g, g ≤ 24 → (bounds k g).1 ≤ (pool g).countP p ∧
    (pool g).countP p ≤ (bounds k g).2
  tri : ∀ a b c, a < b → b < c → c < 14 → p (atom a b) = true →
    p (atom a c) = true → p (atom b c) = true → False
  apart : ∀ a b, Fits a b → b < 6 → p (atom a b) = false
  order : ∀ a b, Fits a b → ∀ i, i < 4 → Weak p a b i
  alpha : ∀ s S T, Need s S T →
    (∀ a ∈ S, ∀ b ∈ S, a < b → p (atom a b) = false) →
    (∀ a ∈ S, ∀ i ∈ T, p (atom a (10+i)) = false) → False

inductive Seed
  | card (g : Nat) (sign : Bool)
  | tri (a b c : Nat)
  | apart (a b : Nat)
  | order (a b i : Nat)
  | alpha (s : Nat) (S T : List Nat)

/-- The witness for a clause identifies one local graph constraint.
Testing containment permits weakening. -/
def check (k m : Nat) : Seed → Bool
  | .card g false => decide (g ≤ 24 ∧
      (pool g).countP (fun i => !(m.testBit i)) < (bounds k g).1)
  | .card g true => decide (g ≤ 24 ∧
      (bounds k g).2 < (pool g).countP (fun i => m.testBit (flip i)))
  | .tri a b c => decide (a < b ∧ b < c ∧ c < 14) &&
      m.testBit (flip (atom a b)) && m.testBit (flip (atom a c)) && m.testBit (flip (atom b c))
  | .apart a b => decide (Fits a b ∧ b < 6) && m.testBit (flip (atom a b))
  | .order a b i => decide (Fits a b ∧ i < 4) &&
      m.testBit (flip (atom a (10+i))) && m.testBit (atom b (10+i)) &&
      (List.range i).all fun j => m.testBit (flip (atom a (10+j))) || m.testBit (atom b (10+j))
  | .alpha s S T => decide (Need s S T) && (S.all fun a =>
      (S.all fun b => !(decide (a < b)) || m.testBit (atom a b)) &&
      T.all fun i => m.testBit (atom a (10+i)))

variable {p : Nat → Bool} {k : Nat}

theorem Diagram.sound (d : Diagram p k) {m : Nat} {s : Seed} (ok : check k m s = true) :
    Holds (fun i => p i = true) m := by
  apply Classical.byContradiction
  intro no
  have off (i : Nat) (hit : m.testBit i = true) : p i = false :=
    Bool.eq_false_iff.mpr fun e => no ⟨i,hit,e⟩
  have on' (i : Nat) (hit : m.testBit (flip i) = true) : p i = true := by
    have := off _ hit
    simpa [d.neg] using this
  cases s with
  | card g sign =>
    cases sign
    · simp only [check,decide_eq_true_eq] at ok
      have u : (pool g).countP p ≤ (pool g).countP (fun i => !(m.testBit i)) := by
        apply List.countP_mono_left
        intro i _ hi
        cases h : m.testBit i
        · rfl
        · simp [off _ h] at hi
      have := d.counts g ok.1
      omega
    · simp only [check,decide_eq_true_eq] at ok
      have u : (pool g).countP (fun i => m.testBit (flip i)) ≤ (pool g).countP p :=
        List.countP_mono_left fun i _ hi => on' i hi
      have := d.counts g ok.1
      omega
  | tri a b c =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨a,b,c⟩,i⟩,j⟩,l⟩ := ok
    exact d.tri _ _ _ a b c (on' _ i) (on' _ j) (on' _ l)
  | apart a b =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    have := on' _ ok.2
    simp [d.apart _ _ ok.1.1 ok.1.2] at this
  | order a b i =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true] at ok
    obtain ⟨⟨⟨⟨fit,lt⟩,h⟩,l⟩,more⟩ := ok
    obtain ⟨j,jl,low,high⟩ := d.order a b fit i lt (on' _ h) (off _ l)
    rcases more j (List.mem_range.mpr jl) with t|t
    · simp [on' _ t] at low
    · simp [off _ t] at high
  | alpha s S T =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,
      Bool.not_eq_true',decide_eq_false_iff_not] at ok
    exact d.alpha s S T ok.1 (fun a ha b hb h => off _ (((ok.2 a ha).1 b hb).resolve_left
      (fun v => v h))) (fun a ha i hi => off _ ((ok.2 a ha).2 i hi))

theorem contradict {f : Nat → Nat} {steps : Nat → List Nat} {input : Nat → Seed} {lo n : Nat}
    (d : Diagram p k) (all : interval (fun i => check k (f i) (input i)) 0 lo = true)
    (run : interval (fun i => trace f i (f i) (steps i)) lo (n+1) = true)
    (stop : f n = 0) : False := by
  refine derived (steps := steps) (lo := lo) (fun i hi => by change p i = true at hi; simp [d.neg,hi]) ?_ ?_ stop
  · intro i hi
    exact d.sound (List.all_eq_true.mp all i (List.mem_range'_1.mpr (by omega)))
  · intro i hi it
    exact List.all_eq_true.mp run i (List.mem_range'_1.mpr (by omega))

end Erdos151.Order67.Master.Priv
