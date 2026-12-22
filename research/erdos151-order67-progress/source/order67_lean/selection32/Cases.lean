import order67_lean.lower33.Lower33

/-! The original-host H32 ranges. The one-based index is part of a price row.
Numerical coverage here is independent of the feasibility of price columns. -/
namespace Erdos151.Order67.Selection32

inductive Mode where
  | plain
  | parity
  | slack
  deriving DecidableEq, Repr

structure PriceCase where
  id : Nat
  e : Nat
  bot : Nat
  top : Nat
  N : Nat
  U : Nat
  mode : Mode
  level : Int
  deriving DecidableEq, Repr

def PriceCase.Fits (c : PriceCase) (e t p : Nat) : Prop :=
  e = c.e ∧ c.bot ≤ t ∧ t ≤ c.top ∧ c.N ≤ p ∧ p ≤ c.U

-- BEGIN cases.py
def rows : List PriceCase :=
  [⟨33, 18, 24, 28, 1, 9, .parity, -1⟩,
   ⟨34, 18, 24, 27, 10, 23, .slack, -1⟩,
   ⟨35, 18, 28, 28, 10, 24, .slack, -1⟩,
   ⟨39, 18, 32, 32, 1, 9, .parity, -1⟩,
   ⟨40, 18, 32, 32, 10, 28, .slack, -1⟩,
   ⟨41, 18, 33, 33, 1, 13, .parity, -1⟩,
   ⟨42, 18, 33, 33, 14, 20, .slack, -1⟩,
   ⟨43, 18, 33, 33, 21, 29, .slack, -1⟩,
   ⟨44, 18, 34, 34, 1, 13, .parity, -1⟩,
   ⟨45, 18, 34, 34, 14, 30, .slack, -1⟩,
   ⟨46, 18, 35, 35, 1, 31, .plain, -1⟩,
   ⟨47, 20, 24, 28, 1, 24, .slack, -1⟩,
   ⟨48, 20, 29, 35, 1, 9, .plain, -1⟩,
   ⟨49, 20, 29, 31, 10, 27, .slack, -1⟩,
   ⟨50, 20, 32, 35, 10, 31, .slack, -1⟩]

def case36 : PriceCase := ⟨36, 18, 28, 31, 1, 9, .parity, -1⟩
-- END cases.py

private theorem fits_cons {e t p : Nat} (a : PriceCase) (l : List PriceCase) :
    (∃ c ∈ a :: l, c.Fits e t p) ↔ a.Fits e t p ∨ ∃ c ∈ l, c.Fits e t p := by
  simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

private theorem fits_nil {e t p : Nat} :
    (∃ c ∈ ([] : List PriceCase), c.Fits e t p) ↔ False := by simp

/-- Agreement even away from the domain where Lower33.cover is used. -/
theorem retained_iff {e t p : Nat} :
    Lower33.retained e t p ↔ ∃ c ∈ rows, c.Fits e t p := by
  have eq (a n u : Nat) : (a ≤ t ∧ t ≤ a ∧ n ≤ p ∧ p ≤ u) ↔
      (t = a ∧ n ≤ p ∧ p ≤ u) := by omega
  simp only [rows, fits_cons, fits_nil, or_false]
  simp only [PriceCase.Fits, eq,
    Lower33.retained, and_or_left, or_assoc]

theorem row_spec {c : PriceCase} (h : c ∈ rows) :
    c.level = -1 ∧ 1 ≤ c.N ∧ c.N ≤ c.U ∧ c.U ≤ 35 ∧
    24 ≤ c.bot ∧ c.bot ≤ c.top ∧ c.top ≤ 35 ∧
    (c.e = 18 ∨ c.e = 20) ∧ (c.mode = .parity → c.e = 18) := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

theorem overlap36 {e t p : Nat} (fits : case36.Fits e t p)
    (skip : e = 18 → t ≤ 28 ∨ 32 ≤ t) :
    t = 28 ∧ ∃ c ∈ rows, c.id = 33 ∧ c.Fits e t p := by
  simp only [case36, PriceCase.Fits] at fits
  refine ⟨by omega, ⟨33, 18, 24, 28, 1, 9, .parity, -1⟩, List.mem_cons_self .., rfl, ?_⟩
  simp only [PriceCase.Fits]
  omega

/-- A missing price is detectable even after all cuts. -/
theorem missing33 : Lower33.retained 18 27 9 ∧
    ¬ ∃ c ∈ rows.tail, c.Fits 18 27 9 := by
  constructor
  · exact Lower33.cover (d := 18) (.inl rfl) (by decide) (by decide)
      (fun _ => .inl (by decide)) (by decide) (by decide) (by decide)
  · simp only [rows, List.tail_cons, fits_cons, fits_nil]
    simp [PriceCase.Fits]

/-- Integer ranges used for the reduced replay, retaining D in the domain. -/
def orders32 (e : Nat) : List Nat :=
  (List.range' 27 9).filter fun t => decide (e ≠ 18 ∨ t ≤ 28 ∨ 32 ≤ t)

def counts32 (t d : Nat) : List Nat :=
  let lo := max 1 (t - d)
  List.range' lo (t + 1 - (d + 4) / 5 - lo)

def Domain (e t d p : Nat) : Prop :=
  (e = 18 ∨ e = 20) ∧ t ∈ orders32 e ∧ d ∈ List.range' e 8 ∧ p ∈ counts32 t d

private theorem mem_interval (x a n : Nat) :
    x ∈ List.range' a n ↔ a ≤ x ∧ x < a + n := by
  simp only [List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨_, _, _⟩
    omega
  · intro h
    exact ⟨x - a, by omega, by omega⟩

theorem domain_iff {e t d p : Nat} : Domain e t d p ↔
    (e = 18 ∨ e = 20) ∧ 27 ≤ t ∧ t ≤ 35 ∧ (e = 18 → t ≤ 28 ∨ 32 ≤ t) ∧
    e ≤ d ∧ d ≤ e + 7 ∧ 1 ≤ p ∧ p ≤ t ∧ t - p ≤ d ∧ d ≤ 5 * (t - p) := by
  simp only [Domain, orders32, List.mem_filter, counts32, mem_interval, decide_eq_true_eq]
  omega

theorem domain_cover {e t d p : Nat} (h : Domain e t d p) :
    ∃ c ∈ rows, c.Fits e t p := by
  obtain ⟨lev, lo, hi, skip, de, _, five, _, _, cost⟩ := domain_iff.mp h
  exact retained_iff.mp (Lower33.cover lev lo hi skip de five cost)

/-- Sum the lengths of the actual P lists, once for each allowed T,D pair. -/
def tupleCount (e : Nat) : Nat :=
  ((orders32 e).map fun t =>
    ((List.range' e 8).map fun d => (counts32 t d).length).sum).sum

theorem tuple_counts : tupleCount 18 = 858 ∧ tupleCount 20 = 1394 := by
  simp only [tupleCount, counts32, List.length_range']
  decide +kernel

theorem witness_missing33 : Domain 18 27 18 9 ∧
    ¬ ∃ c ∈ rows.tail, c.Fits 18 27 9 :=
  ⟨domain_iff.mpr (by decide), missing33.2⟩

/-- After discarding rows 36–38 the retained rectangles are pairwise disjoint. -/
theorem row_unique {a b : PriceCase} {e t p : Nat}
    (ha : a ∈ rows) (hb : b ∈ rows) (fa : a.Fits e t p) (fb : b.Fits e t p) : a = b := by
  have sep : ∀ c ∈ rows, ∀ d ∈ rows, c.e ≠ d.e ∨ c.top < d.bot ∨ d.top < c.bot ∨
      c.U < d.N ∨ d.U < c.N ∨ c = d := by decide +kernel
  have := sep a ha b hb
  unfold PriceCase.Fits at fa fb
  rcases this with h | h | h | h | h | h <;> first | exact h | omega

theorem overlap_count : ((List.range' 18 8).map fun d =>
    ((counts32 28 d).filter fun p => decide (case36.N ≤ p ∧ p ≤ case36.U)).length).sum = 28 := by
  decide +kernel

end Erdos151.Order67.Selection32
