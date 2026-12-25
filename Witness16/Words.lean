import Init

/-!
Finite sets of edge colourings, represented by naturals. Bit i of a table
refers to colouring i. All theorems here use ordinary natural-number
operations and hold for lists of any length.
-/
namespace Erdos151.Witness16

variable {α : Type}

def encode (f : α → Bool) : List α → Nat
  | [] => 0
  | x::xs => 2 * encode f xs + (f x).toNat

theorem encode_lt (f : α → Bool) (l : List α) : encode f l < 2^l.length := by
  induction l with
  | nil => simp [encode]
  | cons a l ih =>
    rw [encode,List.length_cons,Nat.pow_succ]
    cases f a <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem encode_at (f : α → Bool) (l : List α) (j : Nat) (h : j < l.length) :
    (encode f l).testBit j = f l[j] := by
  induction l generalizing j with
  | nil => simp at h
  | cons a l ih =>
    rw [encode]
    cases j with
    | zero =>
      rw [List.getElem_cons_zero,Nat.testBit_zero]
      cases f a <;> simp [Bool.toNat]
    | succ j =>
      rw [List.getElem_cons_succ,Nat.testBit_succ]
      have div : (2 * encode f l + (f a).toNat) / 2 = encode f l := by
        cases f a <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
      rw [div,ih j (Nat.lt_of_succ_lt_succ h)]

theorem encode_split {f g h : α → Bool} {l : List α}
    (eq : ∀ x ∈ l, (f x).toNat = (g x).toNat + (h x).toNat) :
    encode f l = encode g l + encode h l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have y := ih fun z hz => eq z (List.mem_cons_of_mem _ hz)
    simp only [encode,eq x (List.mem_cons_self ..),y]
    omega

def full (d : Nat) := 2^(2^d)-1

def join (l : List α) (f : α → Nat) :=
  l.foldr (fun a r => f a ||| r) 0

def meet (d : Nat) (l : List α) (f : α → Nat) :=
  l.foldr (fun a r => f a &&& r) (full d)

theorem mem_join {l : List α} {f : α → Nat} {j : Nat} :
    (join l f).testBit j = true ↔ ∃ x ∈ l, (f x).testBit j = true := by
  induction l with
  | nil => simp [join]
  | cons a l ih =>
    change (f a ||| join l f).testBit j = true ↔ _
    simp only [Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons,or_and_right,exists_or,exists_eq_left]

theorem mem_meet {d j : Nat} {l : List α} {f : α → Nat} (bound : j < 2^d) :
    (meet d l f).testBit j = true ↔ ∀ x ∈ l, (f x).testBit j = true := by
  induction l with
  | nil => simp [meet,full,bound]
  | cons a l ih =>
    change (f a &&& meet d l f).testBit j = true ↔ _
    simp only [Nat.testBit_and,Bool.and_eq_true,ih,List.forall_mem_cons]

/-- The column for a particular edge. -/
def column : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, i => if d = i then full d <<< (2^d)
    else let x := column d i
         x ||| (x <<< (2^d))

theorem column_lt (d i : Nat) : column d i < 2^(2^d) := by
  induction d with
  | zero => simp [column]
  | succ d ih =>
    have v : full d < 2^(2^d) := by unfold full; have := Nat.two_pow_pos (2^d); omega
    have add : 2^(d+1) = 2^d+2^d := by rw [Nat.pow_succ]; omega
    rw [column,add,Nat.pow_add]
    have shift (x : Nat) (hx : x < 2^(2^d)) :
        x <<< 2^d < 2^(2^d)*2^(2^d) := by
      simpa [Nat.shiftLeft_eq] using Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos (2^d))
    split
    · exact shift _ v
    · rw [← Nat.pow_add]
      refine Nat.or_lt_two_pow (Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))) ?_
      rw [Nat.pow_add]
      exact shift _ ih

theorem mem_column {d i j : Nat} (hi : i < d) (bound : j < 2^d) :
    (column d i).testBit j = j.testBit i := by
  induction d generalizing j with
  | zero => omega
  | succ d ih =>
    have size : 2^(d+1) = 2^d + 2^d := by rw [Nat.pow_succ]; omega
    rw [size] at bound
    rw [column]
    split
    next e =>
      subst i
      rw [Nat.testBit_shiftLeft,full,Nat.testBit_two_pow_sub_one]
      by_cases h : j < 2^d
      · simp [Nat.testBit_lt_two_pow h,Nat.not_le.mpr h]
      · have bit := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
          (Nat.le_of_not_gt h) (show j < 2^(d+1) by omega)
        simp [bit,Nat.le_of_not_gt h,show j-2^d < 2^d by omega]
    next e =>
      have lt : i < d := by omega
      dsimp only
      rw [Nat.testBit_or,Nat.testBit_shiftLeft]
      by_cases h : j < 2^d
      · simp [Nat.not_le.mpr h,ih lt h]
      · have zero := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (column_lt d i) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))
        rw [zero,Bool.false_or,decide_eq_true (Nat.le_of_not_gt h),Bool.true_and,
          ih lt (show j-2^d < 2^d by omega)]
        have eq := Nat.testBit_two_pow_mul_add 1 (b:=j-2^d)
          (show j-2^d < 2^d by omega) i
        rwa [Nat.mul_one,Nat.add_sub_of_le (Nat.le_of_not_gt h),if_pos lt,eq_comm] at eq

def colour (d i : Nat) (b : Bool) :=
  if b then column d i else full d ^^^ column d i

theorem mem_colour {d i j : Nat} {b : Bool} (hi : i < d) (bound : j < 2^d) :
    (colour d i b).testBit j = true ↔ j.testBit i = b := by
  cases b <;> simp [colour,full,bound,mem_column hi bound]

end Erdos151.Witness16
