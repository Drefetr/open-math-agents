import order67_lean.master.FloorBlock

/-! When a sparse Ramsey graph splits, the two independence
bounds may be chosen with sum the original bound. The small
order floors exclude all but the two explicit order splits. -/
namespace Erdos151.Order67.Master.Sparse
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey

def side (r : List Nat) (k : Nat) : List Nat :=
  match k with
  | 1 => core1
  | 2 => core2
  | 3 => core3
  | 4 => core4
  | 5 => core5
  | 6 => core6
  | 7 => core7
  | 8 => core8
  | 9 => r
  | _ => []

def maxSide (k : Nat) : Nat :=
  match k with
  | 1 => 2
  | 2 => 5
  | 3 => 8
  | 4 => 13
  | 5 => 17
  | 6 => 23
  | 7 => 29
  | 8 => 36
  | 9 => 43
  | _ => 0

theorem side_bound {s k : Nat} {r : List Nat}
    (rOk : Valid s r) (top : s ≤ 9) (pos : 1 ≤ k) (le : k ≤ s) :
    Valid k (side r k) ∧ Limit k (maxSide k) := by
  have h : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 :=
    by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨validCore1,limitCore1⟩
  · exact ⟨validCore2,limitCore2⟩
  · exact ⟨validCore3,limitCore3⟩
  · exact ⟨validCore4,limitCore4⟩
  · exact ⟨validCore5,limitCore5⟩
  · exact ⟨validCore6,limitCore6⟩
  · exact ⟨validCore7,limitCore7⟩
  · exact ⟨validCore8,limitCore8⟩
  have z : s = 9 := by omega
  subst s
  exact ⟨rOk,limitCore9⟩

variable {F : Host} {P A B : Set67} {s n m : Nat} {r : List Nat}

/-- One side has cap four and attains its order limit, so every
vertex on that side must have exactly four neighbours. -/
def Exceptional (F : Host) (A B : Set67) : Prop :=
  count A = 13 ∧ (count B = 16 ∨ count B = 17) ∧
    Bound F A 4 ∧ Bound F B 5 ∧
    (∀ i, A i → into F A i = 4) ∧ mass F A A = 52

theorem exception (tf : TF F) (a : Bound F A 4) (b : Bound F B 5)
    (sz : count A = 13) (sz' : count B = 16 ∨ count B = 17) : Exceptional F A B := by
  have lo := validCore4 13 F tf _ a sz
  change 2 * (26 : Int) ≤ mass F A A at lo
  have hi := bound_mass tf a
  rw [sz] at hi
  have eq : mass F A A = 52 := by omega
  refine ⟨sz,sz',a,b,?_,eq⟩
  intro i ai
  have z := split_size ai F
  have d := limitCore3 F tf _ (shrink a ai)
  have upper := deg_upper tf a i
  omega

def checkSplit (s n m : Nat) (r : List Nat) : Bool :=
  (List.range s).all fun i => (List.range n).all fun j =>
    let k := i+1
    let t := s-i
    let a := j+1
    let b := n-a
    decide (b = 0 ∨ maxSide k < a ∨ maxSide t < b ∨
      m < val (side r k) a + val (side r t) b ∨
      (k = 4 ∧ t = 5 ∧ a = 13 ∧ (b = 16 ∨ b = 17)) ∨
      (t = 4 ∧ k = 5 ∧ b = 13 ∧ (a = 16 ∨ a = 17)))

def Separation (F : Host) (P : Set67) : Prop :=
  ∀ A B, Split F P A B → 0 < count A → 0 < count B →
    Exceptional F A B ∨ Exceptional F B A

theorem separation (rOk : Valid s r) (top : s ≤ 9) (pass : checkSplit s n m r = true)
    (tf : TF F) (b : Bound F P (s+1)) (eq : count P = n)
    (hi : mass F P P ≤ 2*(m : Int)) : Separation F P := by
  intro A B a ap bp
  obtain ⟨k,pos,le,l,q⟩ := a.alphas b ap bp
  obtain ⟨v,w⟩ := side_bound rOk top pos (Nat.le_of_lt_succ le)
  obtain ⟨v',w'⟩ := side_bound (k := s+1-k) rOk top (by omega) (by omega)
  have a1 := w F tf _ l
  have a2 := w' F tf _ q
  have u := v (count A) F tf _ l rfl
  have u' := v' (count B) F tf _ q rfl
  have add := a.add
  have h := a.mass_le
  simp only [checkSplit,List.all_eq_true,List.mem_range,decide_eq_true_eq] at pass
  have p := pass (k-1) (by omega) (count A - 1) (by omega)
  rw [show k-1+1 = k by omega,show s-(k-1) = s+1-k by omega,
      show count A-1+1 = count A by omega,show n-count A = count B by omega] at p
  rcases p with e|e|e|e|⟨k4,t5,len,more⟩|⟨t4,k5,len,more⟩
  · omega
  · omega
  · omega
  · omega
  · rw [t5] at q
    rw [k4] at l
    exact .inl (exception tf l q len more)
  rw [t4] at q
  rw [k5] at l
  exact .inr (exception tf q l len more)

end Erdos151.Order67.Master.Sparse
