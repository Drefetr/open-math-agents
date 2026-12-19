import Init

/-! Sparse natural masks. Membership and the mask algebra are unbounded in X. -/
namespace Erdos151.Order67.Partition

structure Key where
  h : Nat
  a : Nat
  E : Nat
  D : Nat
  e : Nat
  j : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq

abbrev Mask := Nat
def live (m : Mask) (x : Nat) : Prop := m.testBit x = true
instance (m : Mask) (x : Nat) : Decidable (live m x) := inferInstanceAs (Decidable (m.testBit x = true))
def subset (m n : Mask) : Bool := m &&& n == m
def disjoint (m n : Mask) : Bool := m &&& n == 0
def union (m n : Mask) : Mask := m ||| n
def inter (m n : Mask) : Mask := m &&& n
def minus (m n : Mask) : Mask := m ^^^ (m &&& n)

variable {m n : Mask} {x : Nat}

@[simp] theorem live_zero : ¬ live 0 x := by simp [live]
@[simp] theorem live_union : live (union m n) x ↔ live m x ∨ live n x := by
  simp [live, union, Nat.testBit_or]
@[simp] theorem live_inter : live (inter m n) x ↔ live m x ∧ live n x := by
  simp [live, inter, Nat.testBit_and]
@[simp] theorem live_minus : live (minus m n) x ↔ live m x ∧ ¬ live n x := by
  unfold minus live
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases m.testBit x <;> cases n.testBit x <;> decide

theorem ext_mask (h : ∀ i, live m i ↔ live n i) : m = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  exact Bool.eq_iff_iff.mpr (h i)

theorem subset_iff : subset m n = true ↔ ∀ i, live m i → live n i := by
  change (inter m n == m) = true ↔ _
  rw [beq_iff_eq]
  constructor
  · intro h i hi
    exact (live_inter.mp (show live (inter m n) i by rw [h]; exact hi)).2
  · intro h
    exact ext_mask fun i => live_inter.trans ⟨And.left, fun hi => ⟨hi, h i hi⟩⟩

theorem disjoint_iff : disjoint m n = true ↔ ∀ i, live m i → ¬ live n i := by
  change (inter m n == 0) = true ↔ _
  rw [beq_iff_eq]
  constructor
  · intro h i hi hj
    have both : live (inter m n) i := live_inter.mpr ⟨hi, hj⟩
    rw [h] at both
    exact live_zero both
  · intro h
    apply ext_mask
    intro i
    simp only [live_inter, live_zero, iff_false]
    exact fun both => h i both.1 both.2

/-- The width parameter is only for reporting cardinalities. -/
def population (m : Mask) : Nat → Nat
  | 0 => 0
  | b+1 => population m b + ((m >>> b) &&& 1)

theorem population_eq (b : Nat) :
    population m b = (List.range b).countP m.testBit := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [population, ih, List.range_succ, List.countP_append, List.countP_cons,
      List.countP_nil, Nat.zero_add, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow,
      Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]
    split <;> omega

def positions (m : Mask) (b : Nat) := (List.range b).filter m.testBit

theorem positions_exact {b : Nat} (bound : m < 2^b) :
    x ∈ positions m b ↔ live m x := by
  rw [positions, List.mem_filter, List.mem_range]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  by_cases small : x < b
  · exact small
  have lt := Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt small))
  simp [live, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt lt] at h

theorem population_length (b : Nat) : population m b = (positions m b).length := by
  rw [population_eq, List.countP_eq_length_filter]; rfl

end Erdos151.Order67.Partition
