import Order67HighLabelProjection
import Order67ZeroMarkHighRanks

/-! Soundness of the rank screen at a zero-mark five-spoke grade ten. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- An actual local terminal at a five-spoke grade ten yields one of the
seven retained-width ranks used in the rooted census. The deficit may
be computed using optimistic upper bounds on the selected spoke counts. -/
theorem zero_mark_root_p_rank
    (e : Fin 14 ↪ Fin n) (neighbors : Fin 14 → Finset (Fin 14))
    (grade spoke cap : Fin 14 → Nat) {I K : Finset (Fin n)} {x : Fin 14} {m : Nat}
    (hBare : ∀ i j, j ∈ neighbors i ↔ Bare G (e i) (e j))
    (hGrade : ∀ i, bareDegree G (e i) = grade i)
    (hSpoke : ∀ i, bareContacts G (univ \ univ.map e) (e i) = spoke i)
    (hI : I.card = 10) (hOldWidth : (neighbors x).card = 5)
    (hOld : ∀ z, z ∈ I ↔ Bare G (e x) z)
    (hInd : G.IsIndepSet K) (hChain : OrdinaryEnlargementChain G I K m)
    (hLow : ∀ z ∉ univ.map e, bareDegree G z ≤ 5)
    (hHigh : ∀ i, grade i ≤ 10) (hZeroMark : ∀ i, spoke i ≤ 7)
    (hNoTD : ∀ i, grade i = 10 → spoke i ≤ 5)
    (hCap : ∀ i, spoke i ≤ cap i) (hm : m ≤ 2)
    (hFloor : (if m = 0 then 63 else if m = 1 then 74 else 84) ≤
      ∑ z ∈ univ \ K, min (bareContacts G K z) 2) :
    let S := highLabels e K
    let p := (neighbors x ∩ S).card
    let w := S.card
    let budget := (∑ i ∈ S, (7 - cap i)) +
      ∑ z ∈ (univ \ S).erase x, (2 - (S ∩ neighbors z).card)
    x ∉ S ∧ (∀ i ∈ S, ∀ j ∈ S, j ∉ neighbors i) ∧
      ((p = 5 ∧ ((w = 5 ∧ budget ≤ 10) ∨
        ((w = 6 ∨ w = 7) ∧ budget ≤ 5) ∨ ((w = 8 ∨ w = 9) ∧ budget ≤ 1))) ∨
       (p = 4 ∧ ((w = 6 ∧ budget ≤ 4) ∨ (w = 8 ∧ budget = 0)))) := by
  classical
  dsimp only
  let S := highLabels e K
  let p := (neighbors x ∩ S).card
  let w := S.card
  let g := ∑ i ∈ S, grade i
  let q := ∑ i ∈ S, if grade i = 10 then (1 : Nat) else 0
  let d := ∑ i ∈ S, (7 - spoke i)
  let dCap := ∑ i ∈ S, (7 - cap i)
  let off := (univ \ S).erase x
  let s := ∑ z ∈ off, (2 - (S ∩ neighbors z).card)
  let F := if m = 0 then 63 else if m = 1 then 74 else 84
  change F ≤ _ at hFloor
  have hReach : m < I.card := by omega
  obtain ⟨hSize, hSource, hIndependent, hKeep, hGrowth, hRaw, hMarked⟩ :=
    labelled_high_terminal_budgets e neighbors grade spoke hBare hGrade hSpoke
      hReach hOld hInd hChain hLow (fun i => (hZeroMark i).trans (by decide)) hFloor
  change F + (I.card - m - 2) + (∑ j ∈ off, ((S ∩ neighbors j).card - 2)) ≤
    5 * (I.card + m - w) + g at hRaw
  change F + (I.card - m - p) + (∑ i ∈ S, (8 - spoke i)) + s ≤
    5 * (I.card + m) + 28 + w at hMarked
  change (neighbors x).card ≤ p + m at hKeep
  change w ≤ p + 2 * m at hGrowth
  have hp : p ≤ 5 := (card_le_card inter_subset_left).trans (le_of_eq hOldWidth)
  have hpw : p ≤ w := card_le_card inter_subset_right
  have hg : g ≤ 9 * w + q := by
    calc
      g ≤ ∑ i ∈ S, (9 + if grade i = 10 then 1 else 0) := by
        apply sum_le_sum
        intro i _
        have hi := hHigh i
        split <;> omega
      _ = 9 * w + q := by simp [sum_add_distrib, w, q, Nat.mul_comm]
  have hq : 2 * q ≤ d := by
    change 2 * (∑ i ∈ S, if grade i = 10 then (1 : Nat) else 0) ≤
      ∑ i ∈ S, (7 - spoke i)
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    by_cases hTen : grade i = 10
    · have hi := hNoTD i hTen
      simp [hTen]
      omega
    · simp [hTen]
  have hDelta : (∑ i ∈ S, (8 - spoke i)) = w + d := by
    calc
      _ = ∑ i ∈ S, (1 + (7 - spoke i)) := by
        apply sum_congr rfl
        intro i _
        have hi := hZeroMark i
        omega
      _ = _ := by simp [sum_add_distrib, w, d]
  have hCapDeficit : dCap ≤ d := by
    apply sum_le_sum
    intro i _
    have hi := hCap i
    omega
  have hw : w ≤ 10 + m := by
    have hCard := congrArg Finset.card (highLabels_map e K)
    rw [card_map] at hCard
    change w = (K ∩ univ.map e).card at hCard
    rw [hCard, ← hI, ← hSize]
    exact card_le_card inter_subset_left
  rw [hI] at hRaw hMarked
  rw [hDelta] at hMarked
  rw [hOldWidth] at hKeep
  have hX : m = 0 → 21 + 5 * w ≤ g := by
    intro h
    simp [F, h] at hRaw
    omega
  have hXI : m = 1 → 26 + 5 * w ≤ g ∧ d + s ≤ p := by
    intro h
    simp [F, h] at hRaw hMarked
    omega
  have hXII : m = 2 → 30 + 5 * w ≤ g ∧ d + s + 4 ≤ p := by
    intro h
    simp [F, h] at hRaw hMarked
    omega
  obtain ⟨hx, hxi, hxii⟩ := zero_mark_five_spoke_ten_terminal_shape
    hKeep hp hpw hGrowth hg hq hX hXI hXII
  refine ⟨hSource, hIndependent, ?_⟩
  change (p = 5 ∧ ((w = 5 ∧ dCap + s ≤ 10) ∨
    ((w = 6 ∨ w = 7) ∧ dCap + s ≤ 5) ∨ ((w = 8 ∨ w = 9) ∧ dCap + s ≤ 1))) ∨
    (p = 4 ∧ ((w = 6 ∧ dCap + s ≤ 4) ∨ (w = 8 ∧ dCap + s = 0)))
  by_cases h : m = 0
  · obtain ⟨hwFive, _⟩ := hx h
    simp [F, h] at hMarked
    omega
  by_cases h' : m = 1
  · have hs := hxi h'
    have hb := (hXI h').2
    omega
  · have hTwo : m = 2 := by omega
    have hs := hxii hTwo
    have hb := (hXII hTwo).2
    omega

end Erdos151.Order67
