import Std

/-!
A dual inequality for a partitioned list of columns. Multiplicities can
be encoded by repetition. To represent rational nonnegative populations,
clear their common denominator in the right sides and mass bounds first.
-/
namespace Erdos151.Order67.Integration.Price
variable {V : Type}

/-- A lower-bound row with nonnegative price, or an equality at any price. -/
structure Row (V : Type) where
  coeff : V → Int
  rhs : Int
  price : Int

def valid (xs : List V) (r : Row V) : Prop :=
  (r.rhs ≤ (xs.map r.coeff).sum ∧ 0 ≤ r.price) ∨
   r.rhs = (xs.map r.coeff).sum

def charge (rs : List (Row V)) (v : V) : Int :=
  (rs.map (fun r => r.price * r.coeff v)).sum

def target (rs : List (Row V)) : Int :=
  (rs.map (fun r => r.price * r.rhs)).sum

private theorem distribute (xs : List V) (r : Row V) (rs : List (Row V)) :
    (xs.map (charge (r :: rs))).sum =
    r.price * (xs.map r.coeff).sum + (xs.map (charge rs)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h : charge (r :: rs) x = r.price * r.coeff x + charge rs x := by
      simp [charge]
    simp only [List.map_cons, List.sum_cons, h, ih, Int.mul_add]
    omega

theorem lower (xs : List V) (rs : List (Row V))
    (ok : ∀ r ∈ rs, valid xs r) :
    target rs ≤ (xs.map (charge rs)).sum := by
  induction rs with
  | nil =>
    clear ok
    induction xs with
    | nil => simp [target]
    | cons x xs ih => simpa [charge, target] using ih
  | cons r rs ih =>
    have h : r.price * r.rhs ≤ r.price * (xs.map r.coeff).sum := by
      rcases ok r (by simp) with ⟨h,p⟩ | h
      · exact Int.mul_le_mul_of_nonneg_left h p
      · rw [h]; exact Int.le_refl _
    have h' := ih (fun s hs => ok s (by simp [hs]))
    rw [distribute]
    simp only [target, List.map_cons, List.sum_cons] at *
    omega

structure Block (V : Type) where
  cols : List V
  mass : Nat
  cap : Int

/-- Exact-size blocks may use negative caps. Upper-bounded blocks use a
nonnegative cap since their actual mass might be smaller. -/
def bounded (f : V → Int) (b : Block V) : Prop :=
  (∀ v ∈ b.cols, f v ≤ b.cap) ∧
  ((b.cols.length ≤ b.mass ∧ 0 ≤ b.cap) ∨ b.cols.length = b.mass)

def budget (bs : List (Block V)) : Int :=
  (bs.map (fun b => (b.mass : Int) * b.cap)).sum

private theorem cap_sum (xs : List V) (f : V → Int) (c : Int)
    (ok : ∀ v ∈ xs, f v ≤ c) :
    (xs.map f).sum ≤ (xs.length : Int) * c := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    have h := ok v (by simp)
    have hs := ih (fun x hx => ok x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

theorem upper (f : V → Int) (bs : List (Block V))
    (ok : ∀ b ∈ bs, bounded f b) :
    ((bs.flatMap Block.cols).map f).sum ≤ budget bs := by
  induction bs with
  | nil => simp [budget]
  | cons b bs ih =>
    have tail := ih (fun b hb => ok b (by simp [hb]))
    obtain ⟨cols,size⟩ := ok b (by simp)
    have h := cap_sum b.cols f b.cap cols
    have m : (b.cols.length : Int) * b.cap ≤ (b.mass : Int) * b.cap := by
      rcases size with ⟨n,p⟩ | n
      · exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr n) p
      · rw [n]; exact Int.le_refl _
    simp only [List.flatMap_cons, List.map_append, List.sum_append, budget,
      List.map_cons, List.sum_cons] at *
    omega

theorem certificate (rs : List (Row V)) (bs : List (Block V))
    (rows : ∀ r ∈ rs, valid (bs.flatMap Block.cols) r)
    (cols : ∀ b ∈ bs, bounded (charge rs) b) :
    target rs ≤ budget bs :=
  Int.le_trans (lower _ rs rows) (upper _ bs cols)

theorem exclude (rs : List (Row V)) (bs : List (Block V))
    (rows : ∀ r ∈ rs, valid (bs.flatMap Block.cols) r)
    (cols : ∀ b ∈ bs, bounded (charge rs) b)
    (gap : budget bs < target rs) : False :=
  Int.not_lt_of_ge (certificate rs bs rows cols) gap

#print axioms certificate
#print axioms exclude
end Erdos151.Order67.Integration.Price
