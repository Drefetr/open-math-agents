import Order67HighLabelProjection

/-! Centered ranks with three or more four-spoke grade-ten neighbors. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- At a bare ten with six old highs, three four-spoke grade tens force X.
The old support then has exactly three grade tens and at least two highs
with six or seven low spokes. -/
theorem zero_mark_three_old_tens_force_x
    (e : Fin 14 ↪ Fin n) (neighbors : Fin 14 → Finset (Fin 14))
    (grade spoke : Fin 14 → Nat) {I K : Finset (Fin n)} {x : Fin 14} {m : Nat}
    (hBare : ∀ i j, j ∈ neighbors i ↔ Bare G (e i) (e j))
    (hGrade : ∀ i, bareDegree G (e i) = grade i)
    (hSpoke : ∀ i, bareContacts G (univ \ univ.map e) (e i) = spoke i)
    (hI : I.card = 10) (hSix : (neighbors x).card = 6)
    (hOld : ∀ z, z ∈ I ↔ Bare G (e x) z)
    (hThree : 3 ≤ ((neighbors x).filter fun i => grade i = 10).card)
    (hInd : G.IsIndepSet K) (hChain : OrdinaryEnlargementChain G I K m)
    (hLow : ∀ z ∉ univ.map e, bareDegree G z ≤ 5)
    (hZeroMark : ∀ i, spoke i ≤ 7)
    (hNoFive : ∀ i, grade i = 10 → spoke i ≤ 4) (hm : m ≤ 2)
    (hFloor : (if m = 0 then 63 else if m = 1 then 74 else 84) ≤
      ∑ z ∈ univ \ K, min (bareContacts G K z) 2) :
    m = 0 ∧ highLabels e K = neighbors x ∧
      ((neighbors x).filter fun i => grade i = 10).card = 3 ∧
      2 ≤ ((neighbors x).filter fun i => 6 ≤ spoke i).card ∧
      (∑ i ∈ neighbors x, (7 - spoke i)) ≤ 11 := by
  classical
  let S := highLabels e K
  let N := neighbors x
  let Q := N.filter fun i => grade i = 10
  let p := (N ∩ S).card
  let d := ∑ i ∈ S, (7 - spoke i)
  let F := if m = 0 then 63 else if m = 1 then 74 else 84
  change F ≤ _ at hFloor
  have hReach : m < I.card := by omega
  obtain ⟨_, _, _, hKeep, hGrowth, _, hMarked⟩ := labelled_high_terminal_budgets
    e neighbors grade spoke hBare hGrade hSpoke hReach hOld hInd hChain hLow
    (fun i => (hZeroMark i).trans (by decide)) hFloor
  change N.card ≤ p + m at hKeep
  change S.card ≤ p + 2 * m at hGrowth
  change F + (I.card - m - p) + (∑ i ∈ S, (8 - spoke i)) + _ ≤
    5 * (I.card + m) + 28 + S.card at hMarked
  have hd : (∑ i ∈ S, (8 - spoke i)) = S.card + d := by
    calc
      _ = ∑ i ∈ S, (1 + (7 - spoke i)) := by
        apply sum_congr rfl
        intro i _
        have hi := hZeroMark i
        omega
      _ = _ := by simp [sum_add_distrib, d]
  have hLost := card_sdiff_add_card_inter N S
  change (N \ S).card + p = N.card at hLost
  have hp : p ≤ 6 := (card_le_card inter_subset_left).trans (le_of_eq hSix)
  have hLostQ : (Q \ S).card ≤ (N \ S).card :=
    card_le_card (sdiff_subset_sdiff_left S (filter_subset _ _))
  have hQS := card_sdiff_add_card_inter Q S
  have hq : 3 * (Q ∩ S).card ≤ d := by
    calc
      _ = ∑ _i ∈ Q ∩ S, (3 : Nat) := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ Q ∩ S, (7 - spoke i) := by
        apply sum_le_sum
        intro i hi
        have h := hNoFive i ((mem_filter.mp (mem_inter.mp hi).1).2)
        omega
      _ ≤ d := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => Nat.zero_le _)
  rw [hI, hd] at hMarked
  change N.card = 6 at hSix
  change 3 ≤ Q.card at hThree
  have hmZero : m = 0 := by
    by_contra h
    by_cases hOne : m = 1
    · simp [F, hOne] at hMarked
      omega
    · have hTwo : m = 2 := by omega
      simp [F, hTwo] at hMarked
      omega
  have hpSix : p = 6 := by omega
  have hSub : N ⊆ S := by
    have hInter : N ∩ S = N := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact hInter ▸ inter_subset_right
  have hSize : S = N := (eq_of_subset_of_card_le hSub (by omega)).symm
  have hdCap : d ≤ 11 := by
    simp [F, hmZero, hpSix] at hMarked
    omega
  have hAllQ : Q ∩ S = Q := inter_eq_left.mpr ((filter_subset _ _).trans hSub)
  rw [hAllQ] at hq
  have hQCard : Q.card = 3 := by omega
  let L := N.filter fun i => 6 ≤ spoke i
  have hPoint (i : Fin 14) : (if grade i = 10 then 1 else 0) +
      (if 6 ≤ spoke i then 0 else 2) ≤ 7 - spoke i := by
    have hi := hZeroMark i
    by_cases hTen : grade i = 10
    · have h := hNoFive i hTen
      simp [hTen, show ¬ 6 ≤ spoke i by omega]
      omega
    · by_cases hSp : 6 ≤ spoke i <;> simp [hTen, hSp] <;> omega
  have hCountQ : (∑ i ∈ N, if grade i = 10 then (1 : Nat) else 0) = Q.card := by
    simp only [Q, card_eq_sum_ones, sum_filter]
  have hCountL : (∑ i ∈ N, if 6 ≤ spoke i then (0 : Nat) else 2) = 2 * (N.card - L.card) := by
    let J := N.filter fun i => ¬ 6 ≤ spoke i
    have hCard : J.card + L.card = N.card := by
      simpa [J, L, add_comm] using
        card_filter_add_card_filter_not (s := N) (fun i => 6 ≤ spoke i)
    calc
      _ = ∑ _i ∈ J, (2 : Nat) := by
        change _ = ∑ _i ∈ N.filter (fun i => ¬ 6 ≤ spoke i), (2 : Nat)
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases hi : 6 ≤ spoke i <;> simp [hi]
      _ = _ := by
        have hJ : J.card = N.card - L.card := by omega
        simp [hJ, Nat.mul_comm]
  have hSum := sum_le_sum (s := N) (fun i _ => hPoint i)
  have hDefEq : (∑ i ∈ N, (7 - spoke i)) = d := by
    change _ = ∑ i ∈ S, (7 - spoke i)
    rw [hSize]
  rw [sum_add_distrib, hCountQ, hCountL, hDefEq] at hSum
  exact ⟨hmZero, hSize, hQCard, by change 2 ≤ L.card; omega, hDefEq.symm ▸ hdCap⟩

end Erdos151.Order67
