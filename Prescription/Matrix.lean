import Init

/-!
# Matrices and relabelling for ten positions

Row i occupies bits 10i through 10i+9. To check that a permutation
sends one matrix into another, pull the target rows by the given map
and the source columns by its inverse. The bitwise inclusion then
checks every ordered pair at once.
-/
namespace Erdos151.Prescription

abbrev Pos := Fin 10

def digit (p i : Nat) : Nat := ((p >>> (4*i)) &&& 15) % 10

def atPos (p : Nat) (i : Pos) : Pos := ⟨digit p i, Nat.mod_lt _ (by decide)⟩

def inverse (p q : Nat) : Bool :=
  (List.range 10).all fun i => digit p (digit q i) == i && digit q (digit p i) == i

theorem inverse_left {p q : Nat} (h : inverse p q) (i : Pos) :
    atPos p (atPos q i) = i :=
  Fin.ext (beq_iff_eq.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))).1)

theorem inverse_right {p q : Nat} (h : inverse p q) (i : Pos) :
    atPos q (atPos p i) = i :=
  Fin.ext (beq_iff_eq.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))).2)

def cell (m : Nat) (i j : Pos) : Bool := m.testBit (10*i.val + j.val)

private def stripe (m p s b r : Nat) : Nat :=
  (((m >>> (digit p r * s)) &&& b) <<< (r*s))

private def pull (m p s b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => pull m p s b k ||| stripe m p s b k

private theorem pull_bit (m p s b k t : Nat) :
    (pull m p s b k).testBit t ↔ ∃ r < k, (stripe m p s b r).testBit t := by
  induction k with
  | zero => simp [pull]
  | succ k ih =>
    rw [pull,Nat.testBit_or,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨r,l,h⟩|h)
      · exact ⟨r,by omega,h⟩
      · exact ⟨k,by omega,h⟩
    · rintro ⟨r,l,h⟩
      by_cases lt : r < k
      · exact .inl ⟨r,lt,h⟩
      · exact .inr ((show r = k by omega) ▸ h)

private def col : Nat := 1239150146850664126585242625

private theorem row_position : ∀ i j r : Pos,
    (10*i.val + j.val ≥ r.val*10 ∧ (1023 : Nat).testBit (10*i.val+j.val-r.val*10)) ↔
      r = i := by decide +kernel

private theorem col_position : ∀ i j r : Pos,
    (10*i.val + j.val ≥ r.val ∧ col.testBit (10*i.val+j.val-r.val)) ↔
      r = j := by decide +kernel

private theorem rows (m p : Nat) (i j : Pos) :
    cell (pull m p 10 1023 10) i j ↔ cell m (atPos p i) j := by
  simp only [cell,pull_bit,stripe,Nat.testBit_shiftLeft,Nat.testBit_and,
    Nat.testBit_shiftRight,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨r,l,ge,h,b⟩
    have eq : r = i.val := congrArg Fin.val ((row_position i j ⟨r,l⟩).mp ⟨ge,b⟩)
    subst r
    change Nat.testBit m (10*digit p i.val + j.val) = true
    rw [show 10*digit p i.val + j.val =
      digit p i.val*10 + (10*i.val + j.val - i.val*10) by omega]
    exact h
  · intro h
    obtain ⟨ge,b⟩ := (row_position i j i).mpr rfl
    refine ⟨i.val,i.isLt,ge,?_,b⟩
    rw [show digit p i.val*10 + (10*i.val + j.val - i.val*10) =
      10*digit p i.val + j.val by omega]
    exact h

private theorem cols (m p : Nat) (i j : Pos) :
    cell (pull m p 1 col 10) i j ↔ cell m i (atPos p j) := by
  simp only [cell,pull_bit,stripe,Nat.testBit_shiftLeft,Nat.testBit_and,
    Nat.testBit_shiftRight,Bool.and_eq_true,decide_eq_true_eq,Nat.mul_one]
  constructor
  · rintro ⟨r,l,ge,h,b⟩
    have eq : r = j.val := congrArg Fin.val ((col_position i j ⟨r,l⟩).mp ⟨ge,b⟩)
    subst r
    rw [show digit p j.val + (10*i.val + j.val - j.val) =
      10*i.val + digit p j.val by omega] at h
    exact h
  · intro h
    obtain ⟨ge,b⟩ := (col_position i j j).mpr rfl
    refine ⟨j.val,j.isLt,ge,?_,b⟩
    rw [show digit p j.val + (10*i.val + j.val - j.val) =
      10*i.val + digit p j.val by omega]
    exact h

def part (m t : Nat) : Bool := (m &&& t) == m

theorem part_cell {m t : Nat} (h : part m t) {i j : Pos} (bit : cell m i j) :
    cell t i j := by
  have e : m &&& t = m := beq_iff_eq.mp h
  have b : cell (m &&& t) i j := e.symm ▸ bit
  rw [cell,Nat.testBit_and] at b
  exact (Bool.and_eq_true_iff.mp b).2

def sends (m t p q : Nat) : Bool :=
  inverse p q && part (pull m q 1 col 10) (pull t p 10 1023 10)

theorem sends_cell {m t p q : Nat} (h : sends m t p q) {i j : Pos} (bit : cell m i j) :
    cell t (atPos p i) (atPos p j) := by
  obtain ⟨inv,sub⟩ := Bool.and_eq_true_iff.mp h
  apply (rows ..).mp
  apply part_cell sub
  apply (cols ..).mpr
  rwa [inverse_right inv]

end Erdos151.Prescription
