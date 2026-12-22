import Order67ElevenAnchorReplayNumeric

/-! Executable finite quantifiers for the local mask replay. -/

namespace Erdos151.Order67

open Finset

def elevenAllFin (n : Nat) (p : Fin n → Bool) : Bool :=
  (List.finRange n).all p

def elevenAnyFin (n : Nat) (p : Fin n → Bool) : Bool :=
  (List.finRange n).any p

theorem eleven_all_fin_iff (n : Nat) (p : Fin n → Bool) :
    elevenAllFin n p = true ↔ ∀ i, p i = true := by
  simp [elevenAllFin, List.all_eq_true]

theorem eleven_any_fin_iff (n : Nat) (p : Fin n → Bool) :
    elevenAnyFin n p = true ↔ ∃ i, p i = true := by
  simp [elevenAnyFin, List.any_eq_true]

/-- Numeric residual selections with no triangle. -/
def elevenLocalTriangleCheck {z : Nat} (rows : Fin z → Nat) (D : Finset (Fin z)) : Bool :=
  elevenAllFin z fun i => elevenAllFin z fun j => elevenAllFin z fun l =>
    decide (i ∈ D → j ∈ D → l ∈ D → ¬
      ((rows i).testBit j.val = true ∧ (rows i).testBit l.val = true ∧
       (rows j).testBit l.val = true))

theorem eleven_local_triangle_check_iff {z : Nat} (rows : Fin z → Nat)
    (D : Finset (Fin z)) : elevenLocalTriangleCheck rows D = true ↔
    ∀ i ∈ D, ∀ j ∈ D, ∀ l ∈ D, ¬
      ((rows i).testBit j.val = true ∧ (rows i).testBit l.val = true ∧
       (rows j).testBit l.val = true) := by
  simp only [elevenLocalTriangleCheck, eleven_all_fin_iff, decide_eq_true_eq]
  aesop

/-- A witnessed edge has a residual, anchor, or private common neighbor. -/
def elevenLocalWitnessCheck {z n : Nat} (rows : Fin z → Nat)
    (anchor : Fin 11 → Nat) (privateMask : Fin n → Nat) (D : Finset (Fin z)) : Bool :=
  elevenAllFin z fun i => elevenAllFin z fun j =>
    if decide (i ∈ D ∧ j ∈ D ∧ (rows i).testBit j.val = true) then
      elevenAnyFin z (fun r => decide ((rows r).testBit i.val = true ∧ (rows r).testBit j.val = true)) ||
      elevenAnyFin 11 (fun b => decide ((anchor b).testBit i.val = true ∧ (anchor b).testBit j.val = true)) ||
      elevenAnyFin n (fun t => decide ((privateMask t).testBit i.val = true ∧ (privateMask t).testBit j.val = true))
    else true

theorem eleven_local_witness_check_iff {z n : Nat} (rows : Fin z → Nat)
    (anchor : Fin 11 → Nat) (privateMask : Fin n → Nat) (D : Finset (Fin z)) :
    elevenLocalWitnessCheck rows anchor privateMask D = true ↔
    ∀ i ∈ D, ∀ j ∈ D, (rows i).testBit j.val = true →
      (∃ r : Fin z, (rows r).testBit i.val = true ∧ (rows r).testBit j.val = true) ∨
      (∃ b : Fin 11, (anchor b).testBit i.val = true ∧ (anchor b).testBit j.val = true) ∨
      (∃ t : Fin n, (privateMask t).testBit i.val = true ∧ (privateMask t).testBit j.val = true) := by
  classical
  simp [elevenLocalWitnessCheck, eleven_all_fin_iff, eleven_any_fin_iff]
  constructor
  · intro h i hi j hj he
    have hh := h i j
    simpa [hi, hj, he, or_assoc] using hh
  · intro h i j
    by_cases hi : i ∈ D
    · by_cases hj : j ∈ D
      · by_cases he : (rows i).testBit j.val = true
        · have hh := h i hi j hj he
          simpa [hi, hj, he, or_assoc] using hh
        · have hf : (rows i).testBit j.val = false := by
            cases hv : (rows i).testBit j.val <;> simp_all
          simp [hf]
      · simp [hj]
    · simp [hi]

/-- No retained anchor forms a triangle with an edge in the selection. -/
def elevenLocalBlockedCheck {z : Nat} (rows : Fin z → Nat)
    (anchor : Fin 11 → Nat) (k : Fin 11) (D : Finset (Fin z)) : Bool :=
  elevenAllFin 11 fun b => elevenAllFin z fun i => elevenAllFin z fun j =>
    decide (b ≠ k → i ∈ D → j ∈ D → (rows i).testBit j.val = true → ¬
      ((anchor b).testBit i.val = true ∧ (anchor b).testBit j.val = true))

theorem eleven_local_blocked_check_iff {z : Nat} (rows : Fin z → Nat)
    (anchor : Fin 11 → Nat) (k : Fin 11) (D : Finset (Fin z)) :
    elevenLocalBlockedCheck rows anchor k D = true ↔
    ∀ b : Fin 11, b ≠ k → ∀ i ∈ D, ∀ j ∈ D, (rows i).testBit j.val = true → ¬
      ((anchor b).testBit i.val = true ∧ (anchor b).testBit j.val = true) := by
  simp only [elevenLocalBlockedCheck, eleven_all_fin_iff, decide_eq_true_eq]
  aesop

/-- Count the private masks which avoid every vertex of a selection. -/
def elevenPrivateAvoidCount {z n : Nat} (privateMask : Fin n → Nat)
    (D : Finset (Fin z)) : Nat :=
  ((univ : Finset (Fin n)).filter fun t =>
    elevenAllFin z (fun i => decide (i ∈ D → (privateMask t).testBit i.val = false)) = true).card

theorem eleven_private_avoid_count_eq {z n : Nat} (privateMask : Fin n → Nat)
    (D : Finset (Fin z)) :
    elevenPrivateAvoidCount privateMask D =
      ((univ : Finset (Fin n)).filter fun t =>
        ∀ i ∈ D, (privateMask t).testBit i.val = false).card := by
  unfold elevenPrivateAvoidCount
  congr 1
  ext t
  simp [eleven_all_fin_iff]
  constructor
  · intro h i hi
    rcases h i with hni | hb
    · exact (hni hi).elim
    · exact hb
  · intro h i
    by_cases hi : i ∈ D
    · exact Or.inr (h i hi)
    · exact Or.inl hi

/-- Executable check of all bounded residual selections for one group. -/
def elevenReplayNumericLocalCheck {z n : Nat} (rows : Fin z → Nat)
    (anchor : Fin 11 → Nat) (k : Fin 11) (privateMask : Fin n → Nat) : Bool :=
  elevenAllFin (2 ^ z) fun d =>
    let D := maskFinset (n := z) d.val
    if elevenLocalTriangleCheck rows D && elevenLocalWitnessCheck rows anchor privateMask D &&
        elevenLocalBlockedCheck rows anchor k D then
      decide (D.card + elevenPrivateAvoidCount privateMask D ≤ 3)
    else true

theorem eleven_replay_numeric_local_check_iff {z n : Nat} (rows : Fin z → Nat)
    (anchor : Fin 11 → Nat) (k : Fin 11) (privateMask : Fin n → Nat) :
    elevenReplayNumericLocalCheck rows anchor k privateMask = true ↔
      ElevenReplayNumericLocal rows anchor k privateMask := by
  rw [elevenReplayNumericLocalCheck, eleven_all_fin_iff]
  constructor
  · intro h d
    dsimp only
    intro hTri hWitness hBlocked
    let D : Finset (Fin z) := maskFinset d.val
    have ht : elevenLocalTriangleCheck rows D = true := (eleven_local_triangle_check_iff rows D).mpr hTri
    have hw : elevenLocalWitnessCheck rows anchor privateMask D = true :=
      (eleven_local_witness_check_iff rows anchor privateMask D).mpr hWitness
    have hb : elevenLocalBlockedCheck rows anchor k D = true :=
      (eleven_local_blocked_check_iff rows anchor k D).mpr hBlocked
    have hd := h d
    change (if elevenLocalTriangleCheck rows D && elevenLocalWitnessCheck rows anchor privateMask D &&
      elevenLocalBlockedCheck rows anchor k D then
      decide (D.card + elevenPrivateAvoidCount privateMask D ≤ 3) else true) = true at hd
    simp [ht, hw, hb] at hd
    simpa only [eleven_private_avoid_count_eq] using hd
  · intro h d
    let D : Finset (Fin z) := maskFinset d.val
    change (if elevenLocalTriangleCheck rows D && elevenLocalWitnessCheck rows anchor privateMask D &&
      elevenLocalBlockedCheck rows anchor k D then
      decide (D.card + elevenPrivateAvoidCount privateMask D ≤ 3) else true) = true
    by_cases ht : elevenLocalTriangleCheck rows D = true
    · by_cases hw : elevenLocalWitnessCheck rows anchor privateMask D = true
      · by_cases hb : elevenLocalBlockedCheck rows anchor k D = true
        · have hd := h d ((eleven_local_triangle_check_iff rows D).mp ht)
            ((eleven_local_witness_check_iff rows anchor privateMask D).mp hw)
            ((eleven_local_blocked_check_iff rows anchor k D).mp hb)
          have hd' : D.card + elevenPrivateAvoidCount privateMask D ≤ 3 := by
            rw [eleven_private_avoid_count_eq]
            convert hd using 1 <;> congr 1 <;> ext t <;> simp [D]
          simpa [ht, hw, hb] using hd'
        · simp [ht, hw, hb]
      · simp [ht, hw]
    · simp [ht]

end Erdos151.Order67
