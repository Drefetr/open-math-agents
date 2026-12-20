import order67_lean.r13prices.R13Interface

/-! A simultaneous round of the Round 13 reverse-offer test. The two
bounds must come from a single token of a single row in the previous
round. A maximum of supplies with no demand threshold would be unsound. -/

namespace Erdos151.Order67.R13
open Reduction Exterior41

def Compatible (d t d' t' : Nat) : Prop :=
  other t = d' - 8 ∧ other t' = d - 8 ∧ code t = code t' ∧
  demand t ≤ supply t' ∧ demand t' ≤ supply t

def Partners (Q : Host) (f : V → Row) : Prop :=
  ∀ x, support Q x → ∀ t ∈ (f x).2, ∃ y, support Q y ∧
    ∃ u ∈ (f y).2, Compatible (f x).1 t (f y).1 u

/-- Independent pair test of Audit.py. -/
def Live (rows : List Row) (r : Row) : Prop :=
  ∀ t ∈ r.2, ∃ s ∈ rows, ∃ u ∈ s.2, Compatible r.1 t s.1 u

namespace Match

def key (a b k : Nat) : Nat := (a * 5 + b) * 1048576 + k

def entries (rows : List Row) : List (Nat × Nat) :=
  rows.flatMap fun r => r.2.map fun t => (r.1,t)

/-- At a fixed key and threshold the stored value is one plus the largest
available supply, or zero if no token is eligible. -/
def peak (k w : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (d,t) :: es =>
    max (if key (d-8) (other t) (code t) = k ∧ demand t ≤ w then supply t + 1 else 0)
      (peak k w es)

def accepts (rows : List Row) (d t : Nat) : Bool :=
  decide (demand t < peak (key (other t) (d-8) (code t)) (supply t) (entries rows))

def prune (rows : List Row) : List Row :=
  rows.filter fun r => r.2.all (accepts rows r.1)

theorem threshold (t : Nat) : supply t < 10 ∧ demand t < 10 := by
  unfold supply demand
  omega

theorem peak_iff {k w n : Nat} {es : List (Nat × Nat)} :
    n < peak k w es ↔ ∃ p ∈ es, key (p.1-8) (other p.2) (code p.2) = k ∧
      demand p.2 ≤ w ∧ n ≤ supply p.2 := by
  induction es with
  | nil => simp [peak]
  | cons p es ih =>
    obtain ⟨d,t⟩ := p
    rw [peak,show ∀ a b : Nat, n < max a b ↔ n < a ∨ n < b from by intros; omega,ih]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    apply or_congr_left
    split <;> omega

theorem accepts_iff {rows : List Row} {d t : Nat} :
    accepts rows d t = true ↔ ∃ s ∈ rows, ∃ u ∈ s.2,
      key (s.1-8) (other u) (code u) = key (other t) (d-8) (code t) ∧
      demand u ≤ supply t ∧ demand t ≤ supply u := by
  rw [accepts,decide_eq_true_iff,peak_iff]
  constructor
  · rintro ⟨p,mem,ok⟩
    obtain ⟨s,hs,hp⟩ := List.mem_flatMap.mp mem
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
    exact ⟨s,hs,u,hu,ok⟩
  · rintro ⟨s,hs,u,hu,ok⟩
    exact ⟨(s.1,u),List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨u,hu,rfl⟩⟩,ok⟩

theorem preserved {rows : List Row} {r : Row} (mem : r ∈ rows) (live : Live rows r) :
    r ∈ prune rows := by
  refine List.mem_filter.mpr ⟨mem,List.all_eq_true.mpr ?_⟩
  intro t ht
  obtain ⟨s,hs,u,hu,a,b,c,e,f⟩ := live t ht
  exact accepts_iff.mpr ⟨s,hs,u,hu,by rw [a,b,c],f,e⟩

/-- The second key position must be a base-five digit. -/
def Bounded (rows : List Row) : Prop :=
  ∀ r ∈ rows, r.1 ≤ 12 ∧ ∀ t ∈ r.2, other t ≤ 4

/-- On the actual encoding the packed maximum test is equivalent to
an explicit search for a partner, including both inequalities. -/
theorem mem_prune {rows : List Row} (bounds : Bounded rows) (r : Row) :
    r ∈ prune rows ↔ r ∈ rows ∧ Live rows r := by
  refine ⟨?_,fun ⟨m,l⟩ => preserved m l⟩
  intro h
  obtain ⟨hr,all⟩ := List.mem_filter.mp h
  refine ⟨hr,?_⟩
  intro t ht
  obtain ⟨s,hs,u,hu,k,f,e⟩ := accepts_iff.mp (List.all_eq_true.mp all t ht)
  have := (bounds r hr).1
  have := (bounds s hs).2 u hu
  have : code t < 1048576 := Nat.mod_lt _ (by decide)
  have : code u < 1048576 := Nat.mod_lt _ (by decide)
  unfold key at k
  exact ⟨s,hs,u,hu,by omega,by omega,by omega,e,f⟩

/-- No-change stopping test, since a filter produces a sublist. -/
theorem stable {rows : List Row} (h : (prune rows).length = rows.length) :
    prune rows = rows :=
  List.filter_sublist.eq_of_length h

/-- After reordering or deduplicating complete rows, the next simultaneous
round has the same membership. Both tables can be compared as sets. -/
theorem prune_congr {rows otherRows : List Row}
    (eq : ∀ r, r ∈ rows ↔ r ∈ otherRows) (r : Row) :
    r ∈ prune rows ↔ r ∈ prune otherRows := by
  simp only [prune,List.mem_filter,List.all_eq_true,accepts_iff,eq]

/-- A fixed number of complete deletion rounds. -/
def sift : Nat → List Row → List Row
  | 0, rows => rows
  | n+1, rows => sift n (prune rows)

theorem sift_eq_of_fixed {rows : List Row} (fixed : prune rows = rows) (n : Nat) :
    sift n rows = rows := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sift,fixed,ih]

/-- Every strict change deletes at least one row. Taking the initial
list length as fuel therefore suffices even without a fixed round count. -/
theorem sift_stable {rows : List Row} {n : Nat} (enough : rows.length ≤ n) :
    prune (sift n rows) = sift n rows := by
  induction n generalizing rows with
  | zero =>
    have : rows = [] := List.length_eq_zero_iff.mp (by omega)
    subst rows
    rfl
  | succ n ih =>
    by_cases same : (prune rows).length = rows.length
    · rw [sift_eq_of_fixed (stable same)]
      exact stable same
    have h : (prune rows).length ≤ rows.length := List.length_filter_le _ _
    rw [sift]
    exact ih (by omega)

def canonical (rows : List Row) : List Row :=
  (rows.mergeSort fun r s => decide (r.1 :: r.2 ≤ s.1 :: s.2)).eraseDups

theorem mem_canonical {rows : List Row} {r : Row} :
    r ∈ canonical rows ↔ r ∈ rows :=
  List.mem_eraseDups.trans List.mem_mergeSort

theorem token_count (ts : List Nat) (t : Nat) :
    (ts.mergeSort).count t = ts.count t := (List.mergeSort_perm ts _).count_eq _

end Match

/-- A finite trace permits complete-row reordering and duplicate removal
at any stage. Each deletion step uses the entire previous list. -/
inductive Prunes (raw : List Row) : List Row → Prop where
  | start : Prunes raw raw
  | step {rows} : Prunes raw rows → Prunes raw (Match.prune rows)
  | reindex {rows next} : Prunes raw rows → (∀ r, r ∈ next ↔ r ∈ rows) → Prunes raw next

theorem Prunes.canonical {raw rows : List Row} (h : Prunes raw rows) :
    Prunes raw (Match.canonical rows) :=
  h.reindex fun _ => Match.mem_canonical

/-- A checked list of explicit pair survivors suffices for a step.
This also permits canonicalisation between successive audit rounds. -/
theorem Prunes.audit {raw rows next : List Row} (h : Prunes raw rows)
    (bounds : Match.Bounded rows)
    (pairs : ∀ r, r ∈ next ↔ r ∈ rows ∧ Live rows r) :
    Prunes raw next :=
  h.step.reindex fun r => (pairs r).trans (Match.mem_prune bounds r).symm

theorem Prunes.sift {raw rows : List Row} (h : Prunes raw rows) (n : Nat) :
    Prunes raw (Match.sift n rows) := by
  induction n generalizing rows with
  | zero => exact h
  | succ n ih => exact ih h.step

theorem Match.prune_mono {a b : List Row} (sub : a ⊆ b) : Match.prune a ⊆ Match.prune b := by
  intro r hr
  obtain ⟨mem,all⟩ := List.mem_filter.mp hr
  refine List.mem_filter.mpr ⟨sub mem,List.all_eq_true.mpr ?_⟩
  intro t ht
  obtain ⟨s,hs,ok⟩ := Match.accepts_iff.mp (List.all_eq_true.mp all t ht)
  exact Match.accepts_iff.mpr ⟨s,sub hs,ok⟩

theorem Prunes.subset {raw rows : List Row} (steps : Prunes raw rows) : rows ⊆ raw := by
  induction steps with
  | start => exact List.Subset.refl _
  | step _ ih => exact fun _ m => ih (List.mem_filter.mp m).1
  | reindex _ eq ih => exact fun r m => ih ((eq r).mp m)

theorem Prunes.keep_fixed {raw rows a : List Row} (steps : Prunes raw rows)
    (sub : a ⊆ raw) (fixed : Match.prune a = a) : a ⊆ rows := by
  induction steps with
  | start => exact sub
  | step _ ih =>
    have h := Match.prune_mono ih
    rw [fixed] at h
    exact h
  | reindex _ eq ih => exact fun r m => (eq r).mpr (ih m)

/-- Any two traces from the same raw table that reach a fixed point
produce exactly the same set, even with different duplicate counts. -/
theorem Prunes.fixed_unique {raw a b : List Row} (ha : Prunes raw a) (hb : Prunes raw b)
    (fa : Match.prune a = a) (fb : Match.prune b = b) (r : Row) :
    r ∈ a ↔ r ∈ b :=
  ⟨fun m => hb.keep_fixed ha.subset fa m,fun m => ha.keep_fixed hb.subset fb m⟩

theorem Prunes.survive {raw rows : List Row} {Q : Host} {f : V → Row}
    (steps : Prunes raw rows) (paired : Partners Q f)
    (initial : ∀ x, support Q x → f x ∈ raw) : ∀ x, support Q x → f x ∈ rows := by
  induction steps with
  | start => exact initial
  | step _ ih =>
    intro x hx
    apply Match.preserved (ih x hx)
    intro t ht
    obtain ⟨y,hy,u,hu,ok⟩ := paired x hx t ht
    exact ⟨f y,ih y hy,u,hu,ok⟩
  | reindex _ eq ih => exact fun x hx => (eq _).mpr (ih x hx)

namespace Match

/- Synthetic orientation, swapped decimal digits, incompatible offers,
an unsupported key followed by a second deletion, and multiplicity. -/
example : prune [(8,[314573023]),(11,[232])] = [(8,[314573023]),(11,[232])] := by decide +kernel
-- With roots swapped, only the degree-eight token can partner with itself.
example : prune [(11,[314573023]),(8,[232])] = [(8,[232])] := by decide +kernel
example : prune [(8,[314573023]),(11,[223])] = [] := by decide +kernel
example : prune [(8,[314573023]),(11,[222,233])] = [] := by decide +kernel
example : sift 1 [(8,[314573023]),(11,[232,300])] = [(8,[314573023])] ∧
    sift 2 [(8,[314573023]),(11,[232,300])] = [] := by decide +kernel
example : (11,[232,232]) ∈ canonical [(11,[232,232]),(11,[232,232])] ∧
    (11,[232]) ∉ canonical [(11,[232,232])] := by
  simp only [mem_canonical]
  decide +kernel

end Match

end Erdos151.Order67.R13
