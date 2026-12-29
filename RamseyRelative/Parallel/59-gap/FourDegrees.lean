import Strengthened

/-! In an extremizer, the degree sum on an independent set bounds the
Ramsey loss less the size of the set. Equality forces disjoint closed
neighbourhoods. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration)
open Erdos151.RamseyRelative.Components (BothRows)

variable {α γ : Type} {d : Enumeration α} {Q : α → α → Prop} {q : Nat}

private def coverOf (N : γ → α → Prop) (xs : List γ) (a : α) : Prop :=
  ∃ i, i ∈ xs ∧ N i a

private theorem cover_sum (d : Enumeration α) (N : γ → α → Prop) (xs : List γ) :
    let u := d.card (coverOf N xs)
    let s := (xs.map fun i => d.card (N i)).sum
    u ≤ s ∧ (s ≤ u → ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → Apart (N i) (N j)) := by
  induction xs with
  | nil =>
    have eq : coverOf N [] = fun _ => False := by funext a; simp [coverOf]
    simp [eq, card_empty]
  | cons x xs ih =>
    have eq : coverOf N (x :: xs) = BothRows (N x) (coverOf N xs) := by
      funext a
      simp [coverOf, BothRows, or_and_right, exists_or]
    simp only [eq, List.map_cons, List.sum_cons]
    obtain ⟨bound, tight⟩ := ih
    have sub := d.union_le (N x) (coverOf N xs)
    refine ⟨by omega, ?_⟩
    intro lower
    have disj : Apart (N x) (coverOf N xs) := by
      intro a ha hb
      have := overlap_card d _ _ a ha hb
      omega
    intro i hi j hj ne a ai aj
    rcases List.mem_cons.mp hi with rfl|mi <;> rcases List.mem_cons.mp hj with rfl|mj
    · exact ne rfl
    · exact disj a ai ⟨j, mj, aj⟩
    · exact disj a aj ⟨i, mi, ai⟩
    · exact tight (by omega) i mi j mj ne a ai aj

/-- Degree sum at arbitrary rank. The index enumeration may be empty. -/
theorem independent_degree_sum (h : Good d q Q) (ext : d.card allV = M q)
    (t : Enumeration γ) (v : γ → α) (inj : Function.Injective v)
    (ind : ∀ i j, ¬ Q (v i) (v j)) :
    let s := (t.labels.map fun i => d.card (Q (v i))).sum
    let k := t.card allV
    M q ≤ M (q-k) + k + s ∧ (M (q-k) + k + s ≤ M q →
      ∀ i j, i ≠ j → Apart (DegreeThree.Insert (v i) (Q (v i)))
        (DegreeThree.Insert (v j) (Q (v j)))) := by
  let I := image v allV
  let N := fun i => DegreeThree.Insert (v i) (Q (v i))
  have independent : Independent Q I := by
    rintro _ _ ⟨i, _, rfl⟩ ⟨j, _, rfl⟩
    exact ind i j
  have sub : Inside (closed Q I) (coverOf N t.labels) := by
    rintro a (⟨i, _, rfl⟩|⟨x, ⟨i, _, rfl⟩, e⟩)
    · exact ⟨i, t.covers i, .inl rfl⟩
    · exact ⟨i, t.covers i, .inr e⟩
  have loss := closed_cost h ext independent
  have size : d.card I = t.card allV := card_image d t inj allV
  rw [size] at loss
  have inc := d.mono _ _ sub
  have sum (xs : List γ) : (xs.map fun i => d.card (N i)).sum =
      xs.length + (xs.map fun i => d.card (Q (v i))).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      have one : d.card (N x) = d.card (Q (v x)) + 1 := d.counts _ _ (h.1.irr _)
      omega
  have total := sum t.labels
  rw [← card_labels] at total
  obtain ⟨ub, eq⟩ := cover_sum d N t.labels
  refine ⟨by omega, ?_⟩
  intro lower i j ne
  exact eq (by omega) i (t.covers i) j (t.covers j) ne

/-- The four-vertex instance at cap at least eight. -/
theorem degree_sum_four (h : Good d q Q) (ext : d.card allV = M q)
    (hq : 8 ≤ q) (v : Fin 4 → α)
    (inj : Function.Injective v) (ind : ∀ i j, ¬ Q (v i) (v j)) :
    let s := d.card (Q (v 0)) + d.card (Q (v 1)) + d.card (Q (v 2)) + d.card (Q (v 3))
    14 ≤ s ∧ (s = 14 → ∀ i j, i ≠ j → Apart (DegreeThree.Insert (v i) (Q (v i)))
      (DegreeThree.Insert (v j) (Q (v j)))) := by
  have loss := gap_four hq
  have bound := independent_degree_sum h ext (indices 4) v inj ind
  have labels : (indices 4).labels = [0, 1, 2, 3] := by decide
  simp only [card_indices, labels, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at bound
  obtain ⟨lower, tight⟩ := bound
  exact ⟨by omega, fun eq => tight (by omega)⟩

theorem fourth_degree (h : Good d q Q) (ext : d.card allV = M q)
    (hq : 8 ≤ q) (v : Fin 4 → α) (inj : Function.Injective v)
    (ind : ∀ i j, ¬ Q (v i) (v j))
    (a : d.card (Q (v 0)) = 3) (b : d.card (Q (v 1)) = 3)
    (c : d.card (Q (v 2)) = 3) :
    5 ≤ d.card (Q (v 3)) ∧ (d.card (Q (v 3)) = 5 →
      ∀ i j, i ≠ j → Apart (DegreeThree.Insert (v i) (Q (v i)))
        (DegreeThree.Insert (v j) (Q (v j)))) := by
  obtain ⟨lower, tight⟩ := degree_sum_four h ext hq v inj ind
  exact ⟨by omega, fun eq => tight (by omega)⟩

theorem degree_sum_eight (h : Good d q Q) (ext : d.card allV = M q)
    (hq : 16 ≤ q) (v : Fin 8 → α)
    (inj : Function.Injective v) (ind : ∀ i j, ¬ Q (v i) (v j)) :
    let s := ((indices 8).labels.map fun i => d.card (Q (v i))).sum
    36 ≤ s ∧ (s = 36 → ∀ i j, i ≠ j → Apart (DegreeThree.Insert (v i) (Q (v i)))
      (DegreeThree.Insert (v j) (Q (v j)))) := by
  have loss := gap_eight hq
  have bound := independent_degree_sum h ext (indices 8) v inj ind
  simp only [card_indices] at bound
  obtain ⟨lower, tight⟩ := bound
  exact ⟨by omega, fun eq => tight (by omega)⟩

end Erdos151.RamseyRelative.Gap
