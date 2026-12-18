import Std

/-! Algebraic part of the closing proof in Order67Finish44.md.
The graph-to-array translation, link tables, coverage bound and rank
bound are hypotheses. The reversal of the three incidence sums and
the resulting contradiction are checked here. -/
namespace Order67Closing44
variable {V : Type}

def total : List V → (V → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + total xs f

def row (xs : List V) (M : V → V → Int) (x : V) := total xs (M x)
def col (xs : List V) (M : V → V → Int) (x : V) := total xs (fun y => M y x)

theorem addTotal (xs : List V) (f g : V → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total, ih]; omega

theorem transpose (xs ys : List V) (M : V → V → Int) :
    total xs (row ys M) = total ys (col xs M) := by
  induction xs with
  | nil =>
    simp only [total]
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [total, col]; omega
  | cons x xs ih =>
    change row ys M x + total xs (row ys M) =
      total ys (fun y => M x y + col xs M y)
    rw [ih, addTotal]
    rfl

theorem mono (xs : List V) (f g : V → Int) (h : ∀ x, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih => simp only [total]; exact Int.add_le_add (h x) ih

theorem cancel (xs : List V) (P : V → V → Int)
    (skew : ∀ x y, P x y + P y x = 0) :
    total xs (row xs P) = 0 := by
  have pair (x : V) (ys : List V) : row ys P x + col ys P x = 0 := by
    unfold row col
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [total]; have := skew x y; omega
  have aux (ys : List V) : total ys (row xs P) + total ys (col xs P) = 0 := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [total]; have := pair y xs; omega
  have := aux xs
  rw [← transpose xs xs P] at this
  omega

/-- Contact count at a nine. Z is the total number of isolated contacts,
E the total edges in the distant sets and K the total centre incidences. -/
theorem centre_bound (Z E K D : Int)
    (isolates : Z ≤ 43 + D - 4*13 + K) (shared : K ≤ 9 + E) :
    Z - E ≤ D := by omega

/-- Exchange of two positions having a common centre. -/
theorem exchange (e dx dy cx cy r D m : Int)
    (deg : 3 ≤ dx ∧ 3 ≤ dy) (contacts : cx + cy ≤ 8 + D)
    (lower : 18 - r - cx - cy ≤ dx + dy)
    (identity : D = 74 - 2*e - r)
    (edges : m ≤ e - dx - dy + 1 + 6 - 2) : m ≤ 34 := by omega

private theorem sumLocal (xs : List V) (n t cost w d b q : V → Int)
    (bound : ∀ x, 2*t x ≤ 12 + 18*n x + cost x + 2*(w x - d x) + b x - q x) :
    2*total xs t ≤ 12*(xs.length : Int) + 18*total xs n + total xs cost +
      2*(total xs w - total xs d) + total xs b - total xs q := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.length_cons, Int.natCast_add, Int.natCast_one]
    have := bound x
    omega

/-- n is the nine indicator. t is the link edge count. D and A are
zero at eights. P is the signed mixed-edge price. W is directed towards
nines. B counts the directed positive codegree-two contributions. -/
theorem exclude (xs : List V) (n t D A : V → Int) (P W B : V → V → Int)
    (order : xs.length = 23) (coverage : total xs n ≤ 18)
    (rank : 552 + 3*total xs n ≤ 2*total xs t)
    (skew : ∀ x y, P x y + P y x = 0)
    (capacity : ∀ x, col xs W x ≤ D x)
    (positive : ∀ x y, B x y ≤ W x y)
    (codegree : ∀ x, col xs B x ≤ A x)
    (links : ∀ x, 2*t x ≤ 12 + 18*n x + row xs P x +
      2*(row xs W x - D x) + row xs B x - min (D x) (A x)) : False := by
  have incoming (x : V) : col xs B x ≤ min (D x) (A x) := by
    have h : col xs B x ≤ col xs W x :=
      mono xs (fun y => B y x) (fun y => W y x) (fun y => positive y x)
    have := capacity x
    have := codegree x
    omega
  have main := sumLocal xs n t (row xs P) (row xs W) D (row xs B)
    (fun x => min (D x) (A x)) links
  rw [order, cancel xs P skew, transpose xs xs W, transpose xs xs B] at main
  have hw := mono xs (col xs W) D capacity
  have hb := mono xs (col xs B) (fun x => min (D x) (A x)) incoming
  omega

#print axioms exclude
#print axioms centre_bound
#print axioms exchange
end Order67Closing44
