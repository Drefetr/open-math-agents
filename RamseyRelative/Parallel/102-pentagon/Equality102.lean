import Weak102

/-! Six-label exclusion. Host extraction and the finite triangle-free witnesses
are external to this module. Mask inequalities use kernel reduction. -/
namespace Erdos151.Weak102.Equality

/-- Add one vertex to a safe set when all its contacts there are marked
and mutually nonadjacent. This applies both at N(5) and at N(b). -/
theorem return_label {V : Type} (E B : V → V → Prop)
    (symm : ∀ x y, E x y → E y x) (irrefl : ∀ x, ¬ E x x)
    (sub : ∀ x y, B x y → E x y) (X : V → Prop) (v : V)
    (old : Safe E B X)
    (marked : ∀ x, X x → E v x → ¬ B v x ∧ ¬ B x v)
    (apart : ∀ x y, X x → X y → E v x → E v y → ¬ E x y) :
    Safe E B (fun x => x = v ∨ X x) := by
  obtain ⟨bare, tri⟩ := old
  constructor
  · intro x y hx hy
    grind
  · intro x y z hx hy hz xy yz zx
    grind

/-- The contradiction in the tight case of (16). For exterior neighbours of b seeing j,
assignment to a full row supplies an adjacent label in the same mask.
The chosen j has no singleton mask. Maximality is the full degree of b. -/
theorem tight_return {V : Type} (E B : V → V → Prop)
    (symm : ∀ x y, E x y → E y x) (irrefl : ∀ x, ¬ E x x)
    (sub : ∀ x y, B x y → E x y)
    (witness : ∀ x y z, E x z → E y z → ¬ B x y)
    (bare : ∀ x y z, B x y → E x z → ¬ E y z)
    (s b j : V) (K : V → Prop) (hj : K j) (old : Safe E B (E b))
    (spoke : ¬ B j s ∧ ¬ B s j)
    (single : ∀ x, E b x → E j x → x ≠ s → ∃ k, K k ∧ k ≠ j ∧ E x k)
    (assigned : ∀ x, E b x → E j x → x ≠ s → B b x ∧
       ∃ i, K i ∧ E x i ∧ ∀ k, K k → E x k → k ≠ i → E i k)
    (full : ¬ Safe E B (fun x => x = j ∨ E b x)) : False := by
  apply full
  apply return_label E B symm irrefl sub (E b) j old
  · intro x bx jx
    by_cases h : x = s
    · exact h.symm ▸ spoke
    obtain ⟨_,i,hi,xi,univ⟩ := assigned x bx jx h
    by_cases eq : i = j
    · obtain ⟨k,hk,ne,xk⟩ := single x bx jx h
      subst i
      have jk := univ k hk xk ne
      exact ⟨witness j x k jk xk, witness x j k xk jk⟩
    · have ji := symm _ _ (univ j hj (symm _ _ jx) (Ne.symm eq))
      exact ⟨witness j x i ji xi, witness x j i xi ji⟩
  · intro x y bx by' jx jy xy
    by_cases h : x = s
    · by_cases g : y = s
      · subst x
        subst y
        exact irrefl s xy
      exact bare b y x (assigned y by' jy g).1 bx (symm _ _ xy)
    exact bare b x y (assigned x bx jx h).1 by' xy

/-- A row at i with no contacts to labels outside N(i) can take all
other labels. Only the two neighbourhood safety hypotheses are needed. -/
theorem row {V : Type} (E B : V → V → Prop)
    (symm : ∀ x y, E x y → E y x) (sub : ∀ x y, B x y → E x y)
    (i s : V) (X J : V → Prop) (left : Safe E B (E i)) (right : Safe E B (E s))
    (pts : ∀ x, X x → E i x) (labs : ∀ x, J x → E s x)
    (clean : ∀ x y, X x → J y → E x y → E i y) :
    Safe E B (fun x => X x ∨ J x) := by
  obtain ⟨b1,t1⟩ := left
  obtain ⟨b2,t2⟩ := right
  constructor
  · intro x y hx hy
    grind
  · intro x y z hx hy hz xy yz zx
    grind

abbrev Mask := Fin 64

def edges : List (Nat × Nat) := [(0,1),(1,2),(2,3),(3,4),(4,0),(0,5)]

def adj (a b : Nat) : Bool := edges.contains (a,b) || edges.contains (b,a)

def labels (m : Mask) : List Nat := (List.range 6).filter (fun i => m.val.testBit i)

def g (m : Mask) : Nat :=
  ((labels m).filter fun i => (labels m).all fun j => i == j || adj i j).length

def hits (m : Mask) : Nat :=
  (edges.filter fun e => m.val.testBit e.1 && m.val.testBit e.2).length

def doubleRow (m : Mask) : Nat := if (labels m).length = 2 ∧ hits m = 1 then 1 else 0
def active (m : Mask) : Nat := if hits m = 0 then 0 else 1
def occupied (m : Mask) : Nat := if m.val = 0 then 0 else 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_count : ∀ m : Mask,
    4 * occupied m + 2 * doubleRow m + hits m + active m ≤
      2 * ((labels m).length + g m) := by decide +kernel

/-- Repeated contact types are counted with multiplicity. -/
theorem sum_count (ms : List Mask) :
    4 * (ms.map occupied).sum + 2 * (ms.map doubleRow).sum +
        (ms.map hits).sum + (ms.map active).sum ≤
      2 * ((ms.map (fun m => (labels m).length)).sum + (ms.map g).sum) := by
  induction ms with
  | nil => decide
  | cons m ms ih =>
    simp only [List.map_cons, List.sum_cons]
    have := local_count m
    omega

/-- The second inequality counts incidences with saturated rows.
The last hypothesis excludes the tight five-contact return. -/
theorem bare_row {l a v p incidence : Nat} (slots : p ≤ 5+v)
    (full : 6 ≤ l+incidence) (overlap : incidence ≤ p+a)
    (tight : v = 0 → p = 5 → incidence = p+a → l+incidence = 6 → False) :
    2 ≤ l+a+2*v := by
  by_cases h : 2 ≤ l+a+2*v
  · exact h
  · exfalso
    apply tight <;> omega

structure Data (C n I : Nat) where
  masks : List Mask
  rest : Nat
  v : Nat
  l : Nat
  partition : n = 8 + (masks.map occupied).sum + rest
  voidRow : rest + 6 + v = C
  degrees : (masks.map (fun m => (labels m).length)).sum + 18 + 2*I ≤ 6*C
  rows : (masks.map g).sum + 30 + l = 6*C
  thick : 6 ≤ (masks.map hits).sum
  deletion : 3 ≤ (masks.map active).sum
  bare : 2 ≤ l + (masks.map doubleRow).sum + 2*v

theorem ceiling {C n I : Nat} (a : Data C n I) : n + 26 + I ≤ 7*C := by
  have := sum_count a.masks
  have h1 := a.partition
  have h2 := a.voidRow
  have h3 := a.degrees
  have h4 := a.rows
  have h5 := a.thick
  have h6 := a.deletion
  have h7 := a.bare
  omega

/-- Only positive input graphs and the ordinary merge are used. -/
structure Seeds (M : Nat → Nat) : Prop where
  merge : ∀ a b, 1 ≤ a → a ≤ b → 3 ≤ b → M a + M b + a + 1 ≤ M (a+b)
  m1 : 2 ≤ M 1
  m12 : 58 ≤ M 12
  m13 : 66 ≤ M 13
  m14 : 73 ≤ M 14
  m15 : 81 ≤ M 15
  m16 : 91 ≤ M 16
  m17 : 97 ≤ M 17
  m18 : 105 ≤ M 18
  m20 : 121 ≤ M 20
  m23 : 142 ≤ M 23
  m26 : 171 ≤ M 26

variable {M : Nat → Nat}

private theorem merge (f : Seeds M) {a b x y : Nat}
    (l : x ≤ M a) (r : y ≤ M b) (ha : 1 ≤ a) (hab : a ≤ b) (hb : 3 ≤ b) :
    x + y + a + 1 ≤ M (a+b) :=
  Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add l r) _) _)
    (f.merge a b ha hab hb)

private theorem interval (f : Seeds M) (n : Nat) (lo : 12 ≤ n) (hi : n < 40) :
    7*n ≤ M n + 26 := by
  have b19 := merge f f.m1 f.m18 (by decide) (by decide) (by decide)
  have b21 := merge f f.m1 f.m20 (by decide) (by decide) (by decide)
  have b22 := merge f f.m1 b21 (by decide) (by decide) (by decide)
  have b24 := merge f f.m1 f.m23 (by decide) (by decide) (by decide)
  have b25 := merge f f.m1 b24 (by decide) (by decide) (by decide)
  have b27 := merge f f.m1 f.m26 (by decide) (by decide) (by decide)
  have b28 := merge f f.m1 b27 (by decide) (by decide) (by decide)
  have b29 := merge f f.m1 b28 (by decide) (by decide) (by decide)
  have b30 := merge f f.m1 b29 (by decide) (by decide) (by decide)
  have b31 := merge f f.m1 b30 (by decide) (by decide) (by decide)
  have b32 := merge f f.m16 f.m16 (by decide) (by decide) (by decide)
  have b33 := merge f f.m16 f.m17 (by decide) (by decide) (by decide)
  have b34 := merge f f.m17 f.m17 (by decide) (by decide) (by decide)
  have b35 := merge f f.m17 f.m18 (by decide) (by decide) (by decide)
  have b36 := merge f f.m18 f.m18 (by decide) (by decide) (by decide)
  have b37 := merge f f.m17 f.m20 (by decide) (by decide) (by decide)
  have b38 := merge f f.m18 f.m20 (by decide) (by decide) (by decide)
  have b39 := merge f b19 f.m20 (by decide) (by decide) (by decide)
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => contradiction
  | 12 => exact Nat.le_trans (by decide) (Nat.add_le_add_right f.m12 26)
  | 13 => exact Nat.le_trans (by decide) (Nat.add_le_add_right f.m13 26)
  | 14 => exact Nat.le_trans (by decide) (Nat.add_le_add_right f.m14 26)
  | 15 => exact Nat.le_trans (by decide) (Nat.add_le_add_right f.m15 26)
  | 16 => exact Nat.le_trans (by decide) (Nat.add_le_add_right f.m16 26)
  | 17 => exact Nat.le_trans (by decide) (Nat.add_le_add_right f.m17 26)
  | 18 => exact Nat.le_trans (by decide) (Nat.add_le_add_right f.m18 26)
  | 19 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b19 26)
  | 20 => exact Nat.le_trans (by decide) (Nat.add_le_add_right f.m20 26)
  | 21 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b21 26)
  | 22 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b22 26)
  | 23 => exact Nat.le_trans (by decide) (Nat.add_le_add_right f.m23 26)
  | 24 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b24 26)
  | 25 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b25 26)
  | 26 => exact Nat.le_trans (by decide) (Nat.add_le_add_right f.m26 26)
  | 27 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b27 26)
  | 28 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b28 26)
  | 29 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b29 26)
  | 30 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b30 26)
  | 31 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b31 26)
  | 32 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b32 26)
  | 33 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b33 26)
  | 34 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b34 26)
  | 35 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b35 26)
  | 36 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b36 26)
  | 37 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b37 26)
  | 38 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b38 26)
  | 39 => exact Nat.le_trans (by decide) (Nat.add_le_add_right b39 26)
  | _+40 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 40 _) hi)

theorem floor {n : Nat} (f : Seeds M) (lo : 12 ≤ n) : 7*n ≤ M n + 26 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 40
    · exact interval f n lo h
    have small := ih (n-20) (by omega) (by omega)
    have step := f.merge 20 (n-20) (by decide) (by omega) (by omega)
    rw [show 20+(n-20)=n by omega] at step
    have := f.m20
    omega

theorem comparison {C n I : Nat} (f : Seeds M) (lo : 12 ≤ C)
    (a : Data C n I) : n+I ≤ M C := by
  have := ceiling a
  have := floor f lo
  omega

#print axioms return_label
#print axioms tight_return
#print axioms row
#print axioms local_count
#print axioms sum_count
#print axioms bare_row
#print axioms ceiling
#print axioms floor
#print axioms comparison

end Erdos151.Weak102.Equality
