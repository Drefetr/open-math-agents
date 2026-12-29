import Weak102

/-! Strict crossing cost and the two projections of a joint defect.
The order comparison at smaller caps, row extraction and positive
triangle-free examples are paper or finite inputs. -/
namespace Erdos151.Weak102.Crossing

/-- An outside point completing an edge of S. -/
def tip {V : Type} (E : V → V → Prop) (S : V → Prop) (v : V) : Prop :=
  ¬ S v ∧ ∃ a b, S a ∧ S b ∧ E a b ∧ E v a ∧ E v b

/-- The safety, two-centre and tip claims on the same selected set.
Cardinality and nonemptiness of the defect are separate order arguments.
Apply with either shore A of the nonisolated part of the selected link. -/
theorem project {V : Type} (E B : V → V → Prop) (s : V) (U A : V → Prop)
    (symm : ∀ a b, E a b → E b a) (irrefl : ∀ a, ¬ E a a)
    (old : Safe E B U) (free : ∀ a, U a → ¬ B s a ∧ ¬ B a s)
    (noLoop : ¬ B s s) (outside : ¬ U s)
    (shore : ∀ a, A a → U a ∧ E s a)
    (split : ∀ a b, U a → U b → E s a → E s b → E a b →
        (A a ∧ ¬ A b) ∨ (¬ A a ∧ A b)) :
    let S := fun a => a = s ∨ A a
    let W := fun a => a = s ∨ U a
    Safe E B S ∧
    (∀ a b, W a → W b → ¬ B a b) ∧
    (∀ a b c, W a → W b → W c → E a b → E b c → E c a →
      (S a ∧ S b) ∨ (S b ∧ S c) ∨ (S c ∧ S a)) ∧
    (∀ v, W v ∧ tip E S v ↔ U v ∧ E s v ∧ ¬ A v ∧ ∃ a, U a ∧ E s a ∧ E a v) := by
  obtain ⟨pairs, triangles⟩ := old
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b ha hb
    grind
  · intro a b c ha hb hc ab bc ca
    grind
  · intro a b ha hb
    grind
  · intro a b c ha hb hc ab bc ca
    grind
  · intro v
    unfold tip
    constructor
    · rintro ⟨hv, hn, a, b, ha, hb, ab, va, vb⟩
      have h : (a = s ∧ A b) ∨ (b = s ∧ A a) := by grind
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact ⟨by grind, symm _ _ va, by grind, b, (shore b h).1, ab, symm _ _ vb⟩
      · exact ⟨by grind, symm _ _ vb, by grind, a, (shore a h).1, symm _ _ ab, symm _ _ va⟩
    · rintro ⟨hv, sv, nv, a, ha, sa, av⟩
      have aa : A a := by grind
      exact ⟨Or.inr hv, by grind, s, a, Or.inl rfl, Or.inr aa, sa, symm _ _ sv, symm _ _ av⟩

variable {M : Nat → Nat}

/-- Positive examples in Crossing.md and the ordinary merge from Weak102. -/
structure Inputs (M : Nat → Nat) : Prop extends Floors M where
  m4 : 13 ≤ M 4
  m5 : 17 ≤ M 5
  m6 : 22 ≤ M 6
  m7 : 27 ≤ M 7
  m14 : 71 ≤ M 14
  m15 : 77 ≤ M 15
  m16 : 85 ≤ M 16
  m17 : 90 ≤ M 17
  m18 : 98 ≤ M 18
  m20 : 115 ≤ M 20

private theorem add (f : Inputs M) {a b x y : Nat}
    (l : x ≤ M a) (r : y ≤ M b) (ha : 1 ≤ a) (hab : a ≤ b) (hb : 3 ≤ b) :
    x + y + a + 1 ≤ M (a+b) :=
  Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add l r) _) _)
    (f.merge a b ha hab hb)

private theorem block (f : Inputs M) (n : Nat) (lo : 16 ≤ n) (hi : n < 32) :
    6*n ≤ M n + 12 := by
  have b1 := f.m1
  have b4 := f.m4
  have b5 := f.m5
  have b6 := f.m6
  have b7 := f.m7
  have b14 := f.m14
  have b15 := f.m15
  have b16 := f.m16
  have b17 := f.m17
  have b18 := f.m18
  have b20 := f.m20
  have b19 : 102 ≤ M 19 := add f b1 b18 (by decide) (by decide) (by decide)
  have b21 : 119 ≤ M 21 := add f b1 b20 (by decide) (by decide) (by decide)
  have b22 : 123 ≤ M 22 := add f b1 b21 (by decide) (by decide) (by decide)
  have b23 : 127 ≤ M 23 := add f b1 b22 (by decide) (by decide) (by decide)
  have b24 : 133 ≤ M 24 := add f b4 b20 (by decide) (by decide) (by decide)
  have b25 : 138 ≤ M 25 := add f b5 b20 (by decide) (by decide) (by decide)
  have b26 : 144 ≤ M 26 := add f b6 b20 (by decide) (by decide) (by decide)
  have b27 : 150 ≤ M 27 := add f b7 b20 (by decide) (by decide) (by decide)
  have b28 : 157 ≤ M 28 := add f b14 b14 (by decide) (by decide) (by decide)
  have b29 : 163 ≤ M 29 := add f b14 b15 (by decide) (by decide) (by decide)
  have b30 : 171 ≤ M 30 := add f b14 b16 (by decide) (by decide) (by decide)
  have b31 : 178 ≤ M 31 := add f b15 b16 (by decide) (by decide) (by decide)
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => contradiction
  | 16 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b16 12)
  | 17 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b17 12)
  | 18 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b18 12)
  | 19 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b19 12)
  | 20 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b20 12)
  | 21 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b21 12)
  | 22 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b22 12)
  | 23 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b23 12)
  | 24 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b24 12)
  | 25 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b25 12)
  | 26 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b26 12)
  | 27 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b27 12)
  | 28 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b28 12)
  | 29 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b29 12)
  | 30 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b30 12)
  | 31 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b31 12)
  | _+32 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 32 _) hi)

theorem floor16 (f : Inputs M) (n : Nat) (lo : 16 ≤ n) : 6*n ≤ M n + 12 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 32
    · exact block f n lo h
    have small := ih (n-16) (by omega) (by omega)
    have step := f.merge 16 (n-16) (by decide) (by omega) (by omega)
    rw [show 16+(n-16)=n by omega] at step
    have := f.m16
    omega

/-- Count with the slack of the zero row added back to its capacity.
m counts all exterior witnesses at zero, w counts the two mate supports
with multiplicity. The last implication comes from the moving deletion. -/
structure Estimates (C n d : Nat) where
  u : Nat
  h : Nat
  r : Nat
  t : Nat
  e : Nat
  m : Nat
  w : Nat
  rows : Count C (n+e) d u h r t
  zero : 1 ≤ m
  mate : 2 ≤ w
  cost : w+u ≤ h
  space : m ≤ 1+e+t
  fresh : m = 1 → r = 0 → 3 ≤ w

theorem strict {C n d : Nat} (a : Estimates C n d) :
    n + 20 ≤ 6*C + d ∧ n + 19 + (a.m-1) + (a.w-2) + a.r ≤ 6*C + d := by
  have b := order a.rows
  have := a.zero
  have := a.mate
  have := a.cost
  have := a.space
  by_cases hm : a.m = 1
  · by_cases hr : a.r = 0
    · have := a.fresh hm hr
      omega
    · omega
  · omega

theorem no_single {C d : Nat} (f : Floors M) (lo : 12 ≤ C)
    (a : Estimates C (M C+1) d) : 2 ≤ d := by
  have := (strict a).1
  have := linear f C lo
  omega

theorem crossing_size {C d : Nat} (f : Inputs M) (lo : 12 ≤ C)
    (a : Estimates C (M C+1) d) :
    6 ≤ d ∧ (14 ≤ C → 8 ≤ d) ∧ (16 ≤ C → 9 ≤ d) := by
  have h := (strict a).1
  by_cases hs : 16 ≤ C
  · have := floor16 f C hs
    omega
  have hcases : C = 12 ∨ C = 13 ∨ C = 14 ∨ C = 15 := by omega
  have := f.m12
  have := f.m13
  have := f.m14
  have := f.m15
  rcases hcases with rfl | rfl | rfl | rfl <;> omega

/-- The rank-80 merge handles a block of forty consecutive ranks.
The induction uses rank 40, so no gap occurs before the next block. -/
theorem high (f : Inputs M) (n : Nat) (lo : 111 ≤ n) : 7*n ≤ M n + 24 := by
  have b40 : 251 ≤ M 40 := add f f.m20 f.m20 (by decide) (by decide) (by decide)
  have b80 : 543 ≤ M 80 := add f b40 b40 (by decide) (by decide) (by decide)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n ≤ 150
    · have aux : ∀ t, 31 ≤ t → 6*t ≤ M t + 8 := by
        intro t ht
        by_cases eq : t = 31
        · subst t
          have b31 : 178 ≤ M 31 := add f f.m15 f.m16 (by decide) (by decide) (by decide)
          omega
        have low := floor16 f (t-16) (by omega)
        have step := f.merge 16 (t-16) (by decide) (by omega) (by omega)
        rw [show 16+(t-16)=t by omega] at step
        have := f.m16
        omega
      have g := aux (n-80) (by omega)
      have step := f.merge (n-80) 80 (by omega) (by omega) (by decide)
      rw [show n-80+80=n by omega] at step
      omega
    have small := ih (n-40) (by omega) (by omega)
    have step := f.merge 40 (n-40) (by decide) (by omega) (by omega)
    rw [show 40+(n-40)=n by omega] at step
    omega

/-- A transversal can be the entire exclusive row at 2.
Its size d and the nonempty common row z fit in the degree bound. -/
theorem cap_limit {C d z I : Nat} (f : Inputs M)
    (a : Estimates C (M C+1) d) (common : 1 ≤ z) (degree : d+z+3+I ≤ C) :
    M C + 24 + I + z ≤ 7*C ∧ C ≤ 110 := by
  have := (strict a).1
  constructor
  · omega
  · by_cases h : 111 ≤ C
    · have b := high f C h
      omega
    · omega

#print axioms project
#print axioms floor16
#print axioms strict
#print axioms no_single
#print axioms crossing_size
#print axioms high
#print axioms cap_limit

end Erdos151.Weak102.Crossing
