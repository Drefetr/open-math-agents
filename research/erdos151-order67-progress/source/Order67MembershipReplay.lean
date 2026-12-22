import Mathlib.Data.List.Sort

/-! Completeness of the canonical membership-column search for one vertex type. -/

namespace Erdos151.Order67

/-- Count all occurrences of columns satisfying a row or pair predicate. -/
def columnCount {C : Type*} (p : C → Bool) (cols : List C) : ℕ :=
  (cols.filter p).length

/-- A trace of the one-type column search. The next column may equal the current
one, since distinct vertices can have the same membership column. -/
inductive ColumnReplay {C I J : Type*} [LinearOrder C]
    (valid : C → Prop) (hit : C → I → Bool) (spend : C → J → Bool) :
    C → ℕ → (I → ℕ) → (J → ℕ) → List C → Prop where
  | stop {start fuel quota cap} (done : ∀ i, quota i = 0) :
      ColumnReplay valid hit spend start fuel quota cap []
  | step {start c fuel quota cap tail}
      (legal : valid c) (nonempty : ∃ i, hit c i = true) (ordered : start ≤ c)
      (fuel_pos : 0 < fuel) (fits : ∀ i, quota i ≤ fuel)
      (row_pos : ∀ i, hit c i = true → 0 < quota i)
      (pair_pos : ∀ j, spend c j = true → 0 < cap j)
      (next : ColumnReplay valid hit spend c (fuel - 1)
        (fun i => quota i - if hit c i then 1 else 0)
        (fun j => cap j - if spend c j then 1 else 0) tail) :
      ColumnReplay valid hit spend start fuel quota cap (c :: tail)

private theorem columnReplay_of_pairwise {C I J : Type*} [LinearOrder C]
    {valid : C → Prop} {hit : C → I → Bool} {spend : C → J → Bool}
    {start : C} {fuel : ℕ} {quota : I → ℕ} {cap : J → ℕ} {cols : List C}
    (sorted : cols.Pairwise (· ≤ ·))
    (legal : ∀ c ∈ cols, valid c ∧ start ≤ c ∧ ∃ i, hit c i = true)
    (fits : cols.length ≤ fuel)
    (rows : ∀ i, columnCount (fun c => hit c i) cols = quota i)
    (pairs : ∀ j, columnCount (fun c => spend c j) cols ≤ cap j) :
    ColumnReplay valid hit spend start fuel quota cap cols := by
  induction cols generalizing start fuel quota cap with
  | nil =>
      exact .stop (fun i => by simpa [columnCount] using (rows i).symm)
  | cons c tail ih =>
      rw [List.pairwise_cons] at sorted
      obtain ⟨hvalid, hstart, hhit⟩ := legal c (by simp)
      refine .step hvalid hhit hstart ?_ ?_ ?_ ?_ ?_
      · simp only [List.length_cons] at fits
        omega
      · intro i
        rw [← rows i]
        exact (List.length_filter_le ..).trans fits
      · intro i hi
        have h := rows i
        simp [columnCount, hi] at h
        omega
      · intro j hj
        have h := pairs j
        simp [columnCount, hj] at h
        omega
      · apply ih sorted.2
        · intro d hd
          exact ⟨(legal d (List.mem_cons_of_mem c hd)).1, sorted.1 d hd,
            (legal d (List.mem_cons_of_mem c hd)).2.2⟩
        · simp only [List.length_cons] at fits
          omega
        · intro i
          have h := rows i
          cases hi : hit c i <;> simp [columnCount, hi] at h ⊢ <;> omega
        · intro j
          have h := pairs j
          cases hj : spend c j <;> simp [columnCount, hj] at h ⊢ <;> omega

/-- Every feasible list of membership columns has a nondecreasing permutation
visited by the residual quota and pair-budget search. -/
theorem exists_canonical_column_replay {C I J : Type*} [LinearOrder C]
    {valid : C → Prop} {hit : C → I → Bool} {spend : C → J → Bool}
    {start : C} {fuel : ℕ} {quota : I → ℕ} {cap : J → ℕ} {cols : List C}
    (legal : ∀ c ∈ cols, valid c ∧ start ≤ c ∧ ∃ i, hit c i = true)
    (fits : cols.length ≤ fuel)
    (rows : ∀ i, columnCount (fun c => hit c i) cols = quota i)
    (pairs : ∀ j, columnCount (fun c => spend c j) cols ≤ cap j) :
    ∃ out : List C, out.Perm cols ∧ out.Pairwise (· ≤ ·) ∧
      ColumnReplay valid hit spend start fuel quota cap out := by
  let out := cols.insertionSort (· ≤ ·)
  have hperm : out.Perm cols := List.perm_insertionSort _ cols
  have hsorted : out.Pairwise (· ≤ ·) := (List.sortedLE_insertionSort (l := cols)).pairwise
  refine ⟨out, hperm, hsorted, columnReplay_of_pairwise hsorted ?_ ?_ ?_ ?_⟩
  · intro c hc
    exact legal c (hperm.mem_iff.mp hc)
  · rwa [hperm.length_eq]
  · intro i
    exact ((hperm.filter _).length_eq).trans (rows i)
  · intro j
    exact ((hperm.filter _).length_eq).le.trans (pairs j)

end Erdos151.Order67
