import order67_lean.certificates.Sparse

/-! H34 uses larger columns than the 13-word sparse evaluator. Split a code
into at most two slices for row evaluation, but count one physical column. -/
namespace Erdos151.Order67.Prices34
open Certificates Sparse

def scale : Int := 100000000000
def mass : Int := 13000

structure Card where
  e : Int
  c : Int
  wCap : Int
  vCap : Int
  cap : Int
  nextCap : Int
  count : Nat
  low : Int
  rawMax : Int
  n : Nat
  eqs : Nat
  prices : Nat
  witness : Nat

def Card.w (a : Card) (i : Nat) : Int :=
  ((a.prices >>> (64*i)) % 18446744073709551616 : Nat) - (9223372036854775808 : Int)

def slices (c : Nat) : List Nat :=
  if c < 2^416 then [c] else [c % 2^416, c / 2^416]

def Card.score (a : Card) (c : Nat) := total (slices c) (priced a.n a.w scale)

def Card.good (a : Card) (c : Nat) : Bool :=
  (slices c).all (fits a.n 13) && decide (a.low ≤ a.score c)

private theorem total_append (xs ys : List Nat) (w : Rate) :
    total (xs ++ ys) w = total xs w + total ys w := by
  unfold total
  induction xs with
  | nil => simp [sumBy]
  | cons x xs ih => simp only [List.cons_append, sumBy, ih, Int.add_assoc]

theorem column_floor {a : Card} {xs : List Nat}
    (cols : ∀ c ∈ xs, a.good c = true) :
    a.low * (xs.length : Int) ≤ total (xs.flatMap slices) (priced a.n a.w scale) := by
  induction xs with
  | nil => simp [total, sumBy]
  | cons c cs ih =>
    have head : a.low ≤ a.score c :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp (cols c (List.mem_cons_self ..))).2
    have tail := ih fun d hd => cols d (List.mem_cons_of_mem _ hd)
    rw [List.flatMap_cons, total_append, List.length_cons, Int.natCast_add, Int.mul_add,
        Int.natCast_one, Int.mul_one, Int.add_comm]
    exact Int.add_le_add head tail

/-- A five-bit length in 32-bit words precedes each code, low end first. -/
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, data =>
    let base := 2^(32 * (data % 32))
    (data / 32 % base) :: unpack n (data / 32 / base)

theorem unpack_length (n data : Nat) : (unpack n data).length = n := by
  induction n generalizing data <;> simp_all [unpack]

structure Block (a : Card) where
  size : Nat
  data : Nat
  checked : (unpack size data).all a.good = true

def Listed {a : Card} (bs : List (Block a)) (c : Nat) : Prop :=
  ∃ r ∈ bs, c ∈ unpack r.size r.data

theorem listed_good {a : Card} {bs : List (Block a)} {c : Nat}
    (h : Listed bs c) : a.good c = true := by
  obtain ⟨r, _, hr⟩ := h
  exact List.all_eq_true.mp r.checked c hr

def occurrences {a : Card} (bs : List (Block a)) : List Nat :=
  bs.flatMap fun r => unpack r.size r.data

theorem occurrences_length {a : Card} (bs : List (Block a)) :
    (occurrences bs).length = (bs.map Block.size).sum := by
  unfold occurrences
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [unpack_length, ih]

end Erdos151.Order67.Prices34
