import Order67HighLabelProjection

/-! Exact width-six XI terminals in the zero-mark branch with no
five-spoke or larger-spoke grade ten. -/
namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- A six-wide XI reached from a bare ten with six old highs retains all six.
When grade tens have at most four spokes, those six are two grade tens with
four spokes and four grade nines with seven spokes. Every omitted noncenter
high receives exactly two bare high crossings. -/
theorem zero_mark_degree_six_xi_exact
    (e : Fin 14 ↪ Fin n) (neighbors : Fin 14 → Finset (Fin 14))
    (grade spoke : Fin 14 → Nat) {I K : Finset (Fin n)} {x : Fin 14}
    (hBare : ∀ i j, j ∈ neighbors i ↔ Bare G (e i) (e j))
    (hGrade : ∀ i, bareDegree G (e i) = grade i)
    (hSpoke : ∀ i, bareContacts G (univ \ univ.map e) (e i) = spoke i)
    (hI : I.card = 10) (hSix : (neighbors x).card = 6)
    (hOld : ∀ z, z ∈ I ↔ Bare G (e x) z)
    (hInd : G.IsIndepSet K) (hChain : OrdinaryEnlargementChain G I K 1)
    (hLow : ∀ z ∉ univ.map e, bareDegree G z ≤ 5)
    (hHigh : ∀ i, grade i ≤ 10) (hZeroMark : ∀ i, spoke i ≤ 7)
    (hNoFive : ∀ i, grade i = 10 → spoke i ≤ 4)
    (hWidth : (highLabels e K).card = 6)
    (hFloor : 74 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) :
    let S := highLabels e K
    S = neighbors x ∧ (S.filter fun i => grade i = 10).card = 2 ∧
      (∀ i ∈ S, (grade i = 10 ∧ spoke i = 4) ∨ (grade i = 9 ∧ spoke i = 7)) ∧
      (∀ z ∈ (univ \ S).erase x, (S ∩ neighbors z).card = 2) := by
  classical
  dsimp only
  let S := highLabels e K
  let off := (univ \ S).erase x
  let p := (neighbors x ∩ S).card
  let q := (S.filter fun i => grade i = 10).card
  let g := ∑ i ∈ S, grade i
  let d := ∑ i ∈ S, (7 - spoke i)
  let extra := ∑ z ∈ off, ((S ∩ neighbors z).card - 2)
  let shortage := ∑ z ∈ off, (2 - (S ∩ neighbors z).card)
  have hw : S.card = 6 := hWidth
  have hp : p ≤ 6 := (card_le_card inter_subset_left).trans (le_of_eq hSix)
  have hSpoke8 (i : Fin 14) : spoke i ≤ 8 := (hZeroMark i).trans (by decide)
  have hm : 1 < I.card := by rw [hI]; decide
  obtain ⟨_, _, _, _, _, hRaw, hMarked⟩ :=
    labelled_high_terminal_budgets e neighbors grade spoke
      hBare hGrade hSpoke hm hOld hInd hChain hLow hSpoke8 hFloor
  change 74 + (I.card - 1 - 2) + extra ≤ 5 * (I.card + 1 - S.card) + g at hRaw
  change 74 + (I.card - 1 - p) + (∑ i ∈ S, (8 - spoke i)) + shortage ≤
    5 * (I.card + 1) + 28 + S.card at hMarked
  have hDelta : (∑ i ∈ S, (8 - spoke i)) = S.card + d := by
    calc
      _ = ∑ i ∈ S, (1 + (7 - spoke i)) := by
        apply sum_congr rfl
        intro i _
        have hi := hZeroMark i
        omega
      _ = _ := by simp [sum_add_distrib, d]
  have hGradePoint (i : Fin 14) : grade i ≤ 9 + if grade i = 10 then 1 else 0 := by
    have hi := hHigh i
    split <;> omega
  have hDeficitPoint (i : Fin 14) : (if grade i = 10 then 3 else 0) ≤ 7 - spoke i := by
    split
    · rename_i h
      have hi := hNoFive i h
      omega
    · exact Nat.zero_le _
  have hIndicators : (∑ i ∈ S, if grade i = 10 then (1 : Nat) else 0) = q := by
    simp only [q, card_eq_sum_ones, sum_filter]
  have hDefSum : (∑ i ∈ S, if grade i = 10 then (3 : Nat) else 0) = 3 * q := by
    calc
      _ = ∑ _i ∈ S.filter (fun i => grade i = 10), (3 : Nat) := by rw [sum_filter]
      _ = _ := by simp [q, Nat.mul_comm]
  have hg : g ≤ 54 + q := by
    calc
      g ≤ ∑ i ∈ S, (9 + if grade i = 10 then 1 else 0) :=
        sum_le_sum fun i _ => hGradePoint i
      _ = _ := by simp [sum_add_distrib, hIndicators, hw]
  have hd : 3 * q ≤ d := by
    rw [← hDefSum]
    exact sum_le_sum fun i _ => hDeficitPoint i
  rw [hI, hw] at hRaw hMarked
  rw [hDelta, hw] at hMarked
  have hValues : q = 2 ∧ g = 56 ∧ p = 6 ∧ d = 6 ∧ extra = 0 ∧ shortage = 0 := by
    omega
  obtain ⟨hq, hgExact, hpExact, hdExact, hExtra, hShort⟩ := hValues
  have hSubset : neighbors x ⊆ S := by
    have hEq : neighbors x ∩ S = neighbors x :=
      eq_of_subset_of_card_le inter_subset_left (by simpa [p, hSix] using hpExact.ge)
    exact hEq ▸ inter_subset_right
  have hSupport : S = neighbors x := (eq_of_subset_of_card_le hSubset (by omega)).symm
  refine ⟨hSupport, hq, ?_, ?_⟩
  · intro i hi
    have hGradeEq : grade i = 9 + if grade i = 10 then 1 else 0 := by
      by_contra hn
      have hTight := sum_lt_sum (fun j _ => hGradePoint j)
        ⟨i, hi, lt_of_le_of_ne (hGradePoint i) hn⟩
      have hTotal : (∑ i ∈ S, (9 + if grade i = 10 then 1 else 0)) = 56 := by
        simp [sum_add_distrib, hIndicators, hw, hq]
      change g < _ at hTight
      rw [hgExact, hTotal] at hTight
      exact (Nat.lt_irrefl 56) hTight
    have hDeficitEq : (if grade i = 10 then 3 else 0) = 7 - spoke i := by
      by_contra hn
      have hTight := sum_lt_sum (fun j _ => hDeficitPoint j)
        ⟨i, hi, lt_of_le_of_ne (hDeficitPoint i) hn⟩
      change _ < d at hTight
      rw [hDefSum, hq, hdExact] at hTight
      exact (Nat.lt_irrefl 6) hTight
    have hBound := hZeroMark i
    by_cases hiTen : grade i = 10
    · simp [hiTen] at hDeficitEq
      exact Or.inl ⟨hiTen, by omega⟩
    · simp [hiTen] at hGradeEq hDeficitEq
      exact Or.inr ⟨hGradeEq, by omega⟩
  · intro z hz
    have hOver := single_le_sum (f := fun j => (S ∩ neighbors j).card - 2)
      (fun _ _ => Nat.zero_le _) hz
    have hUnder := single_le_sum (f := fun j => 2 - (S ∩ neighbors j).card)
      (fun _ _ => Nat.zero_le _) hz
    change (S ∩ neighbors z).card - 2 ≤ extra at hOver
    change 2 - (S ∩ neighbors z).card ≤ shortage at hUnder
    rw [hExtra] at hOver
    rw [hShort] at hUnder
    exact le_antisymm
      (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hOver))
      (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hUnder))

end Erdos151.Order67
