import Order67HighRowProjection

/-! Terminal ranks from a bare nine at one of five eight-spoke marks. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private theorem five_mark_leaf_rank_arithmetic {m w p k F grade cost : ℕ}
    (hm : m ≤ 3) (hWidth : w ≤ 1 + 2 * m) (hp : p ≤ 1)
    (hFloor : F = if m = 0 then 52 else if m = 1 then 63 else if m = 2 then 74 else 84)
    (hRaw : F + (9 - m - 2) ≤ 5 * (9 + m - w) + grade)
    (hGrade : grade + k ≤ 10 * w)
    (hMarked : F + (9 - m - p) + cost ≤ 5 * (9 + m) + 28 + w)
    (hCost : w + 4 - 2 * k ≤ cost) :
    (m = 2 ∧ w = 5 ∧ k = 1 ∧ grade = 49 ∧ cost ≤ 8) ∨
      (m = 3 ∧ w = 7 ∧ 3 ≤ k) := by
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with h0 | h1 | h2 | h3
  · subst m
    simp [hFloor] at hRaw
    omega
  · subst m
    simp [hFloor] at hRaw
    omega
  · subst m
    simp [hFloor] at hRaw hMarked
    have hFive : w = 5 := by omega
    subst w
    exact Or.inl ⟨rfl, rfl, by omega, by omega, by omega⟩
  · subst m
    simp [hFloor] at hRaw hMarked
    have hSeven : w = 7 := by omega
    subst w
    exact Or.inr ⟨rfl, rfl, by omega⟩

/-- With five eight-spoke marks, a terminal at one of the leaves retains
its old high. An XI selects one grade-nine mark and four grade-ten
nonmarks. A XII selects at least three peers at width seven. -/
theorem five_mark_leaf_terminal_of_chain
    {I K H M : Finset (Fin n)} {x : Fin n} {m : ℕ}
    (hH : H.card = 14) (hM : M.card = 5) (hMH : M ⊆ H) (hx : x ∈ M)
    (hOldSize : I.card = 9) (hOldLow : (I \ H).card = 8)
    (hOld : ∀ z ∈ I, Bare G x z) (hChain : OrdinaryEnlargementChain G I K m)
    (hInd : G.IsIndepSet K) (hMax : K.card ≤ 12)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hMarkGrade : ∀ z ∈ M, bareDegree G z ≤ 9)
    (hMarkDegree : ∀ z ∈ M, bareContacts G H z ≤ 1)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hNonmark : ∀ z ∈ H \ M, bareContacts G (univ \ H) z ≤ 7)
    (hFloor : (K.card = 9 → 52 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 10 → 63 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 11 → 74 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 12 → 84 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2)) :
    let S := K ∩ H
    I ∩ H ⊆ K ∧
      ((m = 2 ∧ S.card = 5 ∧ (S ∩ M).card = 1 ∧
        (∀ z ∈ S ∩ M, bareDegree G z = 9) ∧ (∀ z ∈ S \ M, bareDegree G z = 10) ∧
        (∑ z ∈ S, (8 - bareContacts G (univ \ H) z)) +
          (∑ z ∈ (H \ S).erase x, (2 - bareContacts G S z)) ≤ 8) ∨
      (m = 3 ∧ S.card = 7 ∧ 3 ≤ (S ∩ M).card)) := by
  classical
  let S := K ∩ H
  let P := S \ M
  let U := (M \ S).erase x
  let p := ((I ∩ H) ∩ K).card
  let w := S.card
  let k := (S ∩ M).card
  let grade := ∑ z ∈ S, bareDegree G z
  let deficit z := 8 - bareContacts G (univ \ H) z
  let shortage z := 2 - bareContacts G S z
  let cost := (∑ z ∈ S, deficit z) + ∑ z ∈ (H \ S).erase x, shortage z
  have hSize := (enlargement_chain_bounds hChain.toEnlargementChain).1
  have hm : m ≤ 3 := by omega
  have hOldHigh : (I ∩ H).card = 1 := by
    have := card_inter_add_card_sdiff I H
    omega
  have hp : p ≤ 1 := (card_le_card inter_subset_left).trans hOldHigh.le
  let F := if m = 0 then 52 else if m = 1 then 63 else if m = 2 then 74 else 84
  have hFloorF : F ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2 := by
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with h0 | h1 | h2 | h3
    · simpa [F, h0] using hFloor.1 (by omega)
    · simpa [F, h1] using hFloor.2.1 (by omega)
    · simpa [F, h2] using hFloor.2.2.1 (by omega)
    · simpa [F, h3] using hFloor.2.2.2 (by omega)
  obtain ⟨_, hxOut, _, hWidth, hRaw, hMarked⟩ :=
    terminal_high_row_budgets (hMH hx) hH (by omega) hOld hInd hChain hLow hSpokes hFloorF
  change w ≤ p + 2 * m at hWidth
  have hParts := card_inter_add_card_sdiff K H
  change w + (K \ H).card = K.card at hParts
  have hRaw' : F + (9 - m - 2) ≤ 5 * (9 + m - w) + grade := by
    change F + (I.card - m - 2) + _ ≤ 5 * (K \ H).card + grade at hRaw
    omega
  have hMarked' : F + (9 - m - p) + cost ≤ 5 * (9 + m) + 28 + w := by
    change F + (I.card - m - p) + (∑ z ∈ S, deficit z) +
      (∑ z ∈ (H \ S).erase x, shortage z) ≤ 5 * K.card + 28 + w at hMarked
    dsimp [cost]
    omega
  have hChosen := card_inter_add_card_sdiff S M
  change k + P.card = w at hChosen
  have hNotSource : x ∈ M \ S := mem_sdiff.mpr ⟨hx, fun h => hxOut (mem_inter.mp h).1⟩
  have hOmitted := card_sdiff_add_card_inter M S
  rw [inter_comm M S] at hOmitted
  change (M \ S).card + k = M.card at hOmitted
  have hUSize := card_erase_add_one hNotSource
  change U.card + 1 = (M \ S).card at hUSize
  have hDeficit : P.card ≤ ∑ z ∈ S, deficit z := by
    calc
      _ = ∑ _z ∈ P, (1 : ℕ) := by simp
      _ ≤ ∑ z ∈ P, deficit z := by
        apply sum_le_sum
        intro z hz
        have hzH := (mem_inter.mp (mem_sdiff.mp hz).1).2
        have := hNonmark z (mem_sdiff.mpr ⟨hzH, (mem_sdiff.mp hz).2⟩)
        dsimp [deficit]
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (show P ⊆ S from sdiff_subset) (fun _ _ _ => Nat.zero_le _)
  have hShortage : U.card ≤ ∑ z ∈ (H \ S).erase x, shortage z := by
    calc
      _ = ∑ _z ∈ U, (1 : ℕ) := by simp
      _ ≤ ∑ z ∈ U, shortage z := by
        apply sum_le_sum
        intro z hz
        have hzM := (mem_sdiff.mp (mem_of_mem_erase hz)).1
        have hContacts : bareContacts G S z ≤ bareContacts G H z :=
          card_le_card (filter_subset_filter _ inter_subset_right)
        have := hMarkDegree z hzM
        dsimp [shortage]
        omega
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro z hz
          obtain ⟨hne, hzOut⟩ := mem_erase.mp hz
          exact mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨hMH (mem_sdiff.mp hzOut).1, (mem_sdiff.mp hzOut).2⟩⟩
        · exact fun _ _ _ => Nat.zero_le _
  have hCost' : w + 4 - 2 * k ≤ cost := by
    dsimp [cost]
    omega
  have hGradeSplit := sum_sdiff (f := bareDegree G) (show S ∩ M ⊆ S from inter_subset_left)
  rw [sdiff_inter_self_left] at hGradeSplit
  change (∑ z ∈ P, bareDegree G z) + (∑ z ∈ S ∩ M, bareDegree G z) = grade at hGradeSplit
  have hMarkCap (Q : Finset (Fin n)) (hQ : Q ⊆ S ∩ M) :
      (∑ z ∈ Q, bareDegree G z) ≤ 9 * Q.card := by
    simpa [Nat.mul_comm] using (sum_le_sum fun z hz => hMarkGrade z (mem_inter.mp (hQ hz)).2 :
      (∑ z ∈ Q, bareDegree G z) ≤ ∑ _ ∈ Q, 9)
  have hNonmarkCap (Q : Finset (Fin n)) (hQ : Q ⊆ P) :
      (∑ z ∈ Q, bareDegree G z) ≤ 10 * Q.card := by
    simpa [Nat.mul_comm] using (sum_le_sum fun z hz =>
      hHigh z (mem_inter.mp (mem_sdiff.mp (hQ hz)).1).2 :
      (∑ z ∈ Q, bareDegree G z) ≤ ∑ _ ∈ Q, 10)
  have hGrade' : grade + k ≤ 10 * w := by
    have hMarks := hMarkCap (S ∩ M) (fun _ hz => hz)
    have hNonmarks := hNonmarkCap P (fun _ hz => hz)
    change (∑ z ∈ S ∩ M, bareDegree G z) ≤ 9 * k at hMarks
    omega
  have hAlt := five_mark_leaf_rank_arithmetic hm (by omega) hp (show F = _ from rfl)
    hRaw' hGrade' hMarked' hCost'
  have hFull : (K ∩ H).card = (I ∩ H).card + 2 * m := by
    change w = _
    rcases hAlt with h | h <;> omega
  refine ⟨(enlargement_chain_of_full_high_gain hChain.toEnlargementChain hFull).1, ?_⟩
  rcases hAlt with ⟨hm2, hFive, hOne, hGrade49, hCostCap⟩ | hXII
  · left
    have hP : P.card = 4 := by omega
    change (S ∩ M).card = 1 at hOne
    have hMarks := hMarkCap (S ∩ M) (fun _ hz => hz)
    have hNonmarks := hNonmarkCap P (fun _ hz => hz)
    refine ⟨hm2, hFive, hOne, ?_, ?_, hCostCap⟩
    · intro z hz
      have hRest := hMarkCap ((S ∩ M).erase z) (erase_subset _ _)
      rw [card_erase_of_mem hz, hOne] at hRest
      have hSplit := sum_erase_add (S ∩ M) (bareDegree G) hz
      have := hMarkGrade z (mem_inter.mp hz).2
      omega
    · intro z hz
      have hRest := hNonmarkCap (P.erase z) (erase_subset _ _)
      rw [card_erase_of_mem hz, hP] at hRest
      have hSplit := sum_erase_add P (bareDegree G) hz
      have := hHigh z (mem_inter.mp (mem_sdiff.mp hz).1).2
      omega
  · exact Or.inr hXII

end Erdos151.Order67
