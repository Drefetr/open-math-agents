import Init

/-! No mathlib dependencies. Graph extraction and the Ramsey inputs are on paper. -/
namespace Erdos151.Weak102

/-- A relative lower bound from the ordinary merge and positive examples. -/
structure Floors (M : Nat → Nat) : Prop where
  merge : ∀ a b, 1 ≤ a → a ≤ b → 3 ≤ b → M a + M b + a + 1 ≤ M (a+b)
  m1 : 2 ≤ M 1
  m8 : 35 ≤ M 8
  m10 : 45 ≤ M 10
  m11 : 52 ≤ M 11
  m12 : 58 ≤ M 12
  m13 : 63 ≤ M 13

variable {M : Nat → Nat}

private theorem combine (f : Floors M) {a b x y : Nat}
    (l : x ≤ M a) (r : y ≤ M b) (ha : 1 ≤ a) (hab : a ≤ b) (hb : 3 ≤ b) :
    x + y + a + 1 ≤ M (a+b) :=
  Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add l r) _) _) (f.merge a b ha hab hb)

private theorem block (f : Floors M) (n : Nat) (lo : 12 ≤ n) (hi : n < 32) :
    6*n ≤ M n + 19 := by
  have b1 := f.m1
  have b8 := f.m8
  have b10 := f.m10
  have b11 := f.m11
  have b12 := f.m12
  have b13 := f.m13
  have b14 : 67 ≤ M 14 := combine f b1 b13 (by decide) (by decide) (by decide)
  have b15 : 71 ≤ M 15 := combine f b1 b14 (by decide) (by decide) (by decide)
  have b16 : 79 ≤ M 16 := combine f b8 b8 (by decide) (by decide) (by decide)
  have b17 : 83 ≤ M 17 := combine f b1 b16 (by decide) (by decide) (by decide)
  have b18 : 89 ≤ M 18 := combine f b8 b10 (by decide) (by decide) (by decide)
  have b19 : 96 ≤ M 19 := combine f b8 b11 (by decide) (by decide) (by decide)
  have b20 : 102 ≤ M 20 := combine f b8 b12 (by decide) (by decide) (by decide)
  have b21 : 108 ≤ M 21 := combine f b10 b11 (by decide) (by decide) (by decide)
  have b22 : 116 ≤ M 22 := combine f b11 b11 (by decide) (by decide) (by decide)
  have b23 : 122 ≤ M 23 := combine f b11 b12 (by decide) (by decide) (by decide)
  have b24 : 129 ≤ M 24 := combine f b12 b12 (by decide) (by decide) (by decide)
  have b25 : 134 ≤ M 25 := combine f b12 b13 (by decide) (by decide) (by decide)
  have b26 : 140 ≤ M 26 := combine f b13 b13 (by decide) (by decide) (by decide)
  have b27 : 144 ≤ M 27 := combine f b13 b14 (by decide) (by decide) (by decide)
  have b28 : 150 ≤ M 28 := combine f b12 b16 (by decide) (by decide) (by decide)
  have b29 : 156 ≤ M 29 := combine f b13 b16 (by decide) (by decide) (by decide)
  have b30 : 161 ≤ M 30 := combine f b14 b16 (by decide) (by decide) (by decide)
  have b31 : 167 ≤ M 31 := combine f b12 b19 (by decide) (by decide) (by decide)
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => contradiction
  | 12 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b12 19)
  | 13 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b13 19)
  | 14 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b14 19)
  | 15 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b15 19)
  | 16 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b16 19)
  | 17 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b17 19)
  | 18 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b18 19)
  | 19 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b19 19)
  | 20 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b20 19)
  | 21 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b21 19)
  | 22 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b22 19)
  | 23 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b23 19)
  | 24 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b24 19)
  | 25 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b25 19)
  | 26 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b26 19)
  | 27 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b27 19)
  | 28 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b28 19)
  | 29 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b29 19)
  | 30 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b30 19)
  | 31 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b31 19)
  | _+32 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 32 _) hi)

theorem linear (f : Floors M) (n : Nat) (lo : 12 ≤ n) : 6*n ≤ M n + 19 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 32
    · exact block f n lo h
    have small := ih (n-16) (by omega) (by omega)
    have g : 79 ≤ M 16 := combine f f.m8 f.m8 (by decide) (by decide) (by decide)
    have step := f.merge 16 (n-16) (by decide) (by omega) (by omega)
    rw [show 16+(n-16)=n by omega] at step
    omega

/-- The two predicates are actual adjacency and bare adjacency in one host. -/
def Safe {V : Type} (E B : V → V → Prop) (X : V → Prop) : Prop :=
  (∀ a b, X a → X b → ¬ B a b) ∧
  (∀ a b c, X a → X b → X c → E a b → E b c → E c a → False)

/-- Two neighbourhood subsets may share a point. This applies to both
last label rows, with the other label as the shared point. -/
theorem join_at_one {V : Type} (E B : V → V → Prop)
    (symm : ∀ a b, E a b → E b a) (sub : ∀ a b, B a b → E a b)
    (link : ∀ a, Safe E B (E a))
    (x y z : V) (X Y : V → Prop)
    (hx : ∀ a, X a → E x a) (hy : ∀ a, Y a → E y a)
    (xz : E x z) (yz : E y z)
    (apart : ∀ a b, X a → Y b → ¬ E a b) :
    Safe E B (fun a => X a ∨ Y a ∨ a = z) := by
  obtain ⟨bx, tx⟩ := link x
  obtain ⟨by', ty⟩ := link y
  unfold Safe
  constructor
  · intro a b ha hb edge
    grind
  · intro a b c ha hb hc ab bc ca
    grind

/-- The row estimates with the two disjoint overlap corrections.
u counts blocked mates, h their total contacts in the combined row.
r and t count overlaps outside earlier rows. d is the number removed. -/
structure Count (C n d u h r t : Nat) where
  l : Nat
  mates : Nat
  last : Nat
  rest : Nat
  partition : n = 8 + l + mates + last + rest
  first : l + 3 ≤ C + d + u
  paid : 2 + u ≤ h
  middle : mates + 6 + h + r ≤ 2*C
  ends : last + 10 + t ≤ 2*C
  bare : rest + 6 ≤ C

theorem order {C n d u h r t : Nat} (a : Count C n d u h r t) :
    n + 19 + (h - (2+u)) + r + t ≤ 6*C + d := by
  cases a
  omega

theorem defect {C d u h r t : Nat} (f : Floors M) (lo : 12 ≤ C)
    (a : Count C (M C+1) d u h r t) :
    1 + (h - (2+u)) + r + t ≤ d ∧ M C + 20 + (h - (2+u)) + r + t ≤ 6*C + d := by
  have := linear f C lo
  have b := order a
  omega

theorem no_safe_union {C u h r t : Nat} (f : Floors M) (lo : 12 ≤ C)
    (a : Count C (M C+1) 0 u h r t) : False := by
  have := (defect f lo a).1
  omega

#print axioms linear
#print axioms join_at_one
#print axioms order
#print axioms defect
#print axioms no_safe_union

end Erdos151.Weak102
