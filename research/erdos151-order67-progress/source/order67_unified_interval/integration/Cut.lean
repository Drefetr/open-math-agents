import Std

/-!
A deletion may remove edges between surviving active vertices.
Only subgraph inclusion is required for their incidence counts.
-/
namespace Erdos151.Order67.Integration

/-- The old and new degree sums are 8a+E and 8a'+E'.
The lost vertices have degree sum 8c+s, with m internal edges
and t edges crossing to the retained vertices. -/
theorem cut_excess (a a' E E' c s m t retained : Nat)
    (order : a = a' + c) (old : 8*a + E = 8*c + s + retained)
    (lost : 8*c + s = 2*m + t)
    (drop : 8*a' + E' + t ≤ retained) :
    E' + 8*c + 2*s ≤ E + 2*m := by omega

/-- Exact integer Turán deductions for one through ten lost vertices. -/
theorem cut_table (c m : Nat) (lo : 1 ≤ c) (hi : c ≤ 10)
    (turan : 3*m ≤ c*c) :
    2*m + 8 ≤ 8*c ∧
    (2 ≤ c → 2*m + 14 ≤ 8*c) ∧
    (3 ≤ c → c ≤ 9 → 2*m + 18 ≤ 8*c) ∧
    (4 ≤ c → c ≤ 8 → 2*m + 22 ≤ 8*c) ∧
    (5 ≤ c → c ≤ 7 → 2*m + 24 ≤ 8*c) := by
  have cases : c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 ∨ c=9 ∨ c=10 := by
    omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem deletion_step (a a' E E' c s m : Nat)
    (order : a = a' + c) (lo : 1 ≤ c) (hi : c ≤ 10)
    (turan : 3*m ≤ c*c) (cut : E' + 8*c + 2*s ≤ E + 2*m) :
    E' + 8 + 2*s ≤ E ∧ (2 ≤ c → E' + 14 + 2*s ≤ E) ∧
    a' + E' + 9 + 2*s ≤ a + E := by
  obtain ⟨h, h', _⟩ := cut_table c m lo hi turan
  omega

section Graph
variable {V : Type} {B B' : V → V → Bool}

def incidences (G : V → V → Bool) (xs ys : List V) : Nat :=
  (xs.map fun x => (ys.filter (G x)).length).sum

theorem append_left (G : V → V → Bool) (x y z : List V) :
    incidences G (x ++ y) z = incidences G x z + incidences G y z := by
  simp [incidences]

theorem append_right (G : V → V → Bool) (x y z : List V) :
    incidences G x (y ++ z) = incidences G x y + incidences G x z := by
  induction x with
  | nil => simp [incidences]
  | cons v x ih =>
    simp only [incidences, List.map_cons, List.sum_cons, List.filter_append,
      List.length_append] at *
    omega

theorem transpose (symm : ∀ u v, B u v = B v u) (xs ys : List V) :
    incidences B xs ys = incidences B ys xs := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [show y::ys = [y] ++ ys by rfl, append_left, ← ih]
      rfl
  | cons v xs ih =>
    rw [show v::xs = [v] ++ xs by rfl, append_left, append_right, ih]
    congr 1
    clear ih
    induction ys with
    | nil => simp [incidences]
    | cons w ys ih =>
      rw [show w::ys = [w] ++ ys by rfl, append_right, append_left, ih]
      simp [incidences, List.filter_cons, symm w v]; split <;> rfl

theorem subgraph_bound (xs ys : List V)
    (sub : ∀ u ∈ xs, ∀ v ∈ ys, B' u v = true → B u v = true) :
    incidences B' xs ys ≤ incidences B xs ys := by
  induction xs with
  | nil => simp [incidences]
  | cons x xs ih =>
    have tail := ih (fun u hu => sub u (by simp [hu]))
    have part := sub x (by simp)
    rw [show x::xs = [x] ++ xs by rfl, append_left, append_left]
    apply Nat.add_le_add _ tail
    clear tail ih sub
    simp only [incidences, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have := ih (fun u hu => part u (by simp [hu]))
      have step := part y (by simp)
      cases h : B' x y <;> cases k : B x y <;>
        simp [h,k] at step ⊢ <;> omega

/-- Count incidences in the old relation B on lost ++ kept, and in
the surviving subgraph B' on kept. No induced-subgraph equality is needed. -/
theorem graph_cut (lost kept : List V) (E E' s m : Nat)
    (symm : ∀ u v, B u v = B v u)
    (sub : ∀ u ∈ kept, ∀ v ∈ kept, B' u v = true → B u v = true)
    (old : 8*(lost ++ kept).length + E = incidences B (lost ++ kept) (lost ++ kept))
    (new : 8*kept.length + E' = incidences B' kept kept)
    (degrees : 8*lost.length + s = incidences B lost (lost ++ kept))
    (inside : 2*m = incidences B lost lost) :
    E' + 8*lost.length + 2*s ≤ E + 2*m := by
  apply cut_excess (lost ++ kept).length kept.length E E' lost.length s m
    (incidences B lost kept) (incidences B kept (lost ++ kept))
  · simp [Nat.add_comm]
  · rw [old, append_left, degrees]
  · rw [degrees, append_right, inside]
  · rw [new, append_right, transpose symm kept lost, Nat.add_comm]
    exact Nat.add_le_add_left (subgraph_bound kept kept sub) _

private theorem partition_length (p : V → Bool) (xs : List V) :
    xs.length = (xs.filter p).length + (xs.filter (fun u => !p u)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

private theorem partition_rows (G : V → V → Bool) (p : V → Bool) (xs ys : List V) :
    incidences G xs ys =
      incidences G (xs.filter p) ys + incidences G (xs.filter (fun u => !p u)) ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [incidences, h] at * <;> omega

private theorem rows_bound (G : V → V → Bool) (xs ys : List V) (d : Nat)
    (bound : ∀ x ∈ xs, (ys.filter (G x)).length ≤ d) :
    incidences G xs ys ≤ xs.length * d := by
  induction xs with
  | nil => simp [incidences]
  | cons x xs ih =>
    have tail := ih (fun v hv => bound v (by simp [hv]))
    have head := bound x (by simp)
    rw [show x::xs = [x] ++ xs by rfl, append_left, List.length_append,
        Nat.add_mul]
    exact Nat.add_le_add (by simpa [incidences] using head) tail

private theorem max_vertex (f : V → Nat) (xs : List V) (ne : xs ≠ []) :
    ∃ v ∈ xs, ∀ u ∈ xs, f u ≤ f v := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : xs = []
    · subst xs; exact ⟨x, by simp, by simp⟩
    obtain ⟨y,hy,hm⟩ := ih h
    rcases Nat.le_total (f x) (f y) with xy|yx
    · refine ⟨y, by simp [hy], ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact xy
      · exact hm u hu
    · refine ⟨x, by simp, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact Nat.le_refl _
      · exact Nat.le_trans (hm u hu) yx

/-- At a maximum degree vertex v, all incidences off the square N(v) × N(v)
are bounded by twice the number of rows outside N(v) times deg(v). -/
private theorem max_split (symm : ∀ u v, B u v = B v u) (xs : List V) (ne : xs ≠ []) :
    ∃ v ∈ xs, ∃ e : Nat,
      xs.length = (xs.filter (B v)).length + e ∧
      incidences B xs xs ≤ incidences B (xs.filter (B v)) (xs.filter (B v))
        + 2*(e*(xs.filter (B v)).length) := by
  obtain ⟨v, hv, hm⟩ := max_vertex (fun x => (xs.filter (B x)).length) xs ne
  let n := xs.filter (B v)
  let y := xs.filter (fun u => !B v u)
  refine ⟨v,hv,y.length,partition_length (B v) xs,?_⟩
  have cost : incidences B y xs ≤ y.length * n.length :=
    rows_bound B y xs n.length (fun u hu => hm u (List.mem_filter.mp hu).1)
  have part (ys : List V) : incidences B xs ys = incidences B n ys + incidences B y ys :=
    partition_rows B (B v) xs ys
  change incidences B xs xs ≤ incidences B n n + 2*(y.length*n.length)
  have h := part xs
  have h' := part y
  have h'' := part n
  rw [transpose symm xs y] at h'
  rw [transpose symm xs n, transpose symm y n] at h''
  omega

private theorem twice_product (a b : Nat) : 2*a*b ≤ a*a + b*b := by
  rcases Nat.le_total a b with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    grind

private theorem mantel_arith (d e t : Nat) (bound : t ≤ 2*(e*d)) :
    2*t ≤ (d+e)*(d+e) := by
  have := twice_product d e
  grind

private theorem turan_arith (d e t r : Nat) (bound : t ≤ r + 2*(e*d))
    (inner : 2*r ≤ d*d) : 3*t ≤ 2*((d+e)*(d+e)) := by
  have := twice_product d (2*e)
  grind

private theorem mantel (symm : ∀ u v, B u v = B v u) (xs : List V)
    (free : ∀ u ∈ xs, ∀ v ∈ xs, ∀ w ∈ xs,
      B u v = true → B u w = true → B v w = true → False) :
    2*incidences B xs xs ≤ xs.length * xs.length := by
  by_cases empty : xs = []
  · subst xs; simp [incidences]
  obtain ⟨v,hv,e,sz,cost⟩ := max_split symm xs empty
  let n := xs.filter (B v)
  have zero : incidences B n n ≤ n.length * 0 := by
    apply rows_bound
    intro x hx
    obtain ⟨hx',vx⟩ := List.mem_filter.mp hx
    apply Classical.byContradiction
    intro h
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp (by omega :
      0 < (n.filter (B x)).length))
    obtain ⟨hy',xy⟩ := List.mem_filter.mp hy
    obtain ⟨hy'',vy⟩ := List.mem_filter.mp hy'
    exact free v hv x hx' y hy'' vx vy xy
  rw [sz]
  apply mantel_arith
  rw [Nat.mul_zero] at zero
  exact Nat.le_trans cost (by rw [Nat.le_zero.mp zero, Nat.zero_add]; exact Nat.le_refl _)

/-- Turán for a symmetric Boolean relation on a vertex list.
For a simple graph the six adjacency hypotheses force distinct vertices. -/
theorem turan_four (symm : ∀ u v, B u v = B v u) (xs : List V) (m : Nat)
    (free : ∀ u ∈ xs, ∀ v ∈ xs, ∀ w ∈ xs, ∀ z ∈ xs,
      B u v = true → B u w = true → B u z = true →
      B v w = true → B v z = true → B w z = true → False)
    (inside : 2*m = incidences B xs xs) :
    3*m ≤ xs.length * xs.length := by
  by_cases empty : xs = []
  · subst xs; simp [incidences] at inside ⊢; omega
  obtain ⟨v,hv,e,sz,cost⟩ := max_split symm xs empty
  have inner := mantel symm (xs.filter (B v)) (by
    intro x hx y hy z hz
    obtain ⟨hx',vx⟩ := List.mem_filter.mp hx
    obtain ⟨hy',vy⟩ := List.mem_filter.mp hy
    obtain ⟨hz',vz⟩ := List.mem_filter.mp hz
    exact free v hv x hx' y hy' z hz' vx vy vz)
  have := turan_arith _ _ _ _ cost inner
  rw [← sz] at this
  omega

/-- A single step on any K₄-free symmetric relation, deleting 1 to 10
vertices and possibly further edges. The order of the retained vertices
is fixed in the two degree sums. -/
theorem graph_deletion (lost kept : List V) (E E' s m : Nat)
    (symm : ∀ u v, B u v = B v u)
    (free : ∀ u ∈ lost, ∀ v ∈ lost, ∀ w ∈ lost, ∀ z ∈ lost,
      B u v = true → B u w = true → B u z = true →
      B v w = true → B v z = true → B w z = true → False)
    (sub : ∀ u ∈ kept, ∀ v ∈ kept, B' u v = true → B u v = true)
    (old : 8*(lost ++ kept).length + E = incidences B (lost ++ kept) (lost ++ kept))
    (new : 8*kept.length + E' = incidences B' kept kept)
    (degrees : 8*lost.length + s = incidences B lost (lost ++ kept))
    (inside : 2*m = incidences B lost lost)
    (lo : 1 ≤ lost.length) (hi : lost.length ≤ 10) :
    E' + 8 + 2*s ≤ E ∧ (2 ≤ lost.length → E' + 14 + 2*s ≤ E) ∧
    kept.length + E' + 9 + 2*s ≤ (lost ++ kept).length + E :=
  deletion_step _ _ E E' lost.length s m (by simp [Nat.add_comm]) lo hi
    (turan_four symm lost m free inside)
    (graph_cut lost kept E E' s m symm sub old new degrees inside)

end Graph

#print axioms cut_excess
#print axioms cut_table
#print axioms deletion_step
#print axioms graph_cut
#print axioms turan_four
#print axioms graph_deletion
end Erdos151.Order67.Integration
