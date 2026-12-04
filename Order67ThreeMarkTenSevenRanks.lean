import Order67HighRowProjection

/-! Terminal rank constraints from a bare ten with three old high neighbors. -/

set_option maxHeartbeats 1000000

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private theorem three_mark_ten_seven_arithmetic
    {m p w k grade d s : ℕ}
    (hm : m ≤ 2) (hp : p ≤ 3) (hpOld : 3 ≤ p + m)
    (hWidth : w ≤ p + 2 * m)
    (hFloor : (m = 0 → 71 ≤ 5 * (10 - w) + grade) ∧
      (m = 1 → 81 ≤ 5 * (11 - w) + grade) ∧
      (m = 2 → 90 ≤ 5 * (12 - w) + grade))
    (hGrade : grade + k ≤ 10 * w)
    (hMarked : (if m = 0 then 63 else if m = 1 then 74 else 84) + (10 - m - p) + d + s ≤
      5 * (10 + m) + 28 + w)
    (hD : w - k ≤ d) (hS : 3 - k ≤ s) :
    m = 2 ∧ w = 7 ∧ p = 3 ∧ 2 ≤ k ∧
      (k = 2 → d = 5 ∧ s = 1) := by
  have hwUpper : w ≤ 3 + 2 * m := by omega
  have hmEq : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hmEq with h0 | h1 | h2
  · have hraw := hFloor.1 h0
    subst m
    omega
  · have hraw := hFloor.2.1 h1
    subst m
    omega
  · have hRaw := hFloor.2.2 h2
    subst m
    have hGradeLow : 30 + 5 * w ≤ grade := by omega
    have hKBound : 2 * k + p ≥ 7 := by
      have := hMarked
      simp at this
      omega
    have hk : 2 ≤ k := by omega
    have hwLow : 6 ≤ w := by omega
    have hwSeven : w = 7 := by
      by_contra hnw
      have hwSix : w ≤ 6 := by omega
      have hGradeUpper : grade ≤ 10 * w - k := by omega
      omega
    have hpThree : p = 3 := by omega
    refine ⟨rfl, hwSeven, hpThree, hk, ?_⟩
    intro hkTwo
    have hDExact : d = 5 := by
      have := hMarked
      simp at this
      omega
    have hSExact : s = 1 := by
      have := hMarked
      simp at this
      omega
    exact ⟨hDExact, hSExact⟩

/-- A terminal reached from a bare `(10,7)` high with three old high
neighbors must make two enlargements and use all seven possible high slots.
At least two of those slots are marks. If exactly two marks are selected,
the selected-nonmark deficit, omitted-mark shortage, and other omitted-high
shortage sums are forced to their minimum values. -/
theorem three_mark_ten_seven_terminal_ranks
    {I K H M : Finset (Fin n)} {x : Fin n} {m : ℕ}
    (hH : H.card = 14) (hM : M.card = 3) (hMH : M ⊆ H)
    (hx : x ∈ H) (hxM : x ∉ M)
    (hI : I.card = 10) (hILow : (I \ H).card = 7)
    (hOld : ∀ z ∈ I, Bare G x z)
    (hChain : OrdinaryEnlargementChain G I K m)
    (hInd : G.IsIndepSet K) (hMax : K.card ≤ 12)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hMarkGrade : ∀ z ∈ M, bareDegree G z ≤ 9)
    (hMarkSpokes : ∀ z ∈ M, bareContacts G (univ \ H) z = 8)
    (hMarkDegree : ∀ z ∈ M, bareContacts G H z ≤ 1)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hNonmark : ∀ z ∈ H \ M, bareContacts G (univ \ H) z ≤ 7)
    (hFloor : (K.card = 10 → 63 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 11 → 74 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 12 → 84 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2)) :
    let S := K ∩ H
    let P := S \ M
    let U := M \ S
    m = 2 ∧ S.card = 7 ∧ ((I ∩ H) ⊆ K) ∧ 2 ≤ (S ∩ M).card ∧
      ((S ∩ M).card = 2 →
        (∑ z ∈ P, (8 - bareContacts G (univ \ H) z)) = 5 ∧
        (∑ z ∈ U, (2 - bareContacts G S z)) = 1 ∧
        (∑ z ∈ (H \ S) \ (M ∪ {x}), (2 - bareContacts G S z)) = 0) := by
  classical
  let S := K ∩ H
  let P := S \ M
  let U := M \ S
  let p := ((I ∩ H) ∩ K).card
  let w := S.card
  let k := (S ∩ M).card
  let grade := ∑ z ∈ S, bareDegree G z
  let deficit z := 8 - bareContacts G (univ \ H) z
  let shortage z := 2 - bareContacts G S z
  let d := ∑ z ∈ S, deficit z
  let s := ∑ z ∈ (H \ S).erase x, shortage z
  have hSize := (enlargement_chain_bounds hChain.toEnlargementChain).1
  rw [hI] at hSize
  have hmBound : m ≤ 2 := by omega
  have hOldHigh : (I ∩ H).card = 3 := by
    have hh := card_inter_add_card_sdiff I H
    omega
  have hpBound : p ≤ 3 := (card_le_card inter_subset_left).trans hOldHigh.le
  have hpOld : 3 ≤ p + m := by
    have hLost := card_sdiff_add_card_inter (I ∩ H) K
    have hLostBound : ((I ∩ H) \ K).card ≤ m :=
      (card_le_card (sdiff_subset_sdiff_left K inter_subset_left)).trans
        (enlargement_chain_bounds hChain.toEnlargementChain).2.1
    change ((I ∩ H) \ K).card + p = (I ∩ H).card at hLost
    omega
  have hxOut : x ∉ K := by
    intro hxK
    have hLost := (enlargement_chain_bounds hChain.toEnlargementChain).2.1
    have hPart := card_sdiff_add_card_inter I K
    have hContact : 0 < (I ∩ K).card := by omega
    have hpositive : 0 < bareContacts G K x := by
      apply lt_of_lt_of_le hContact
      apply card_le_card
      intro z hz
      exact mem_filter.mpr ⟨(mem_inter.mp hz).2, hOld z (mem_inter.mp hz).1⟩
    obtain ⟨z, hz⟩ := card_pos.mp hpositive
    obtain ⟨hzK, hxz⟩ := mem_filter.mp hz
    exact hInd hxK hzK hxz.1.ne hxz.1
  have hFloorF :
      (if m = 0 then 63 else if m = 1 then 74 else 84) ≤
        ∑ z ∈ univ \ K, min (bareContacts G K z) 2 := by
    have hmCases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hmCases with h0 | h1 | h2
    · simpa [h0] using hFloor.1 (by omega)
    · simpa [h1] using hFloor.2.1 (by omega)
    · simpa [h2] using hFloor.2.2 (by omega)
  obtain ⟨_, _, _, hWidth, hRaw, hMarked⟩ :=
    terminal_high_row_budgets hx hH (by omega) hOld hInd hChain hLow hSpokes hFloorF
  change w ≤ p + 2 * m at hWidth
  have hPartsEarly := card_inter_add_card_sdiff K H
  change w + (K \ H).card = K.card at hPartsEarly
  have hLowCount : (K \ H).card = 10 + m - w := by omega
  have hParts := card_inter_add_card_sdiff K H
  change w + (K \ H).card = K.card at hParts
  have hRaw' :
      (if m = 0 then 63 else if m = 1 then 74 else 84) + (10 - m - 2) ≤
        5 * (10 + m - w) + grade := by
    change (if m = 0 then 63 else if m = 1 then 74 else 84) + (I.card - m - 2) + _ ≤
      5 * (K \ H).card + grade at hRaw
    have hRawRewritten := hRaw
    rw [hI, hLowCount] at hRawRewritten
    exact (Nat.le_add_right _ _).trans hRawRewritten
  have hMarked' :
      (if m = 0 then 63 else if m = 1 then 74 else 84) + (10 - m - p) + d + s ≤
        5 * (10 + m) + 28 + w := by
    change (if m = 0 then 63 else if m = 1 then 74 else 84) + (I.card - m - p) +
      (∑ z ∈ S, deficit z) + (∑ z ∈ (H \ S).erase x, shortage z) ≤
      5 * K.card + 28 + S.card at hMarked
    rw [hI, hSize] at hMarked
    change (if m = 0 then 63 else if m = 1 then 74 else 84) + (10 - m - p) + d + s ≤
      5 * (10 + m) + 28 + w at hMarked
    exact hMarked
  have hChoose := card_inter_add_card_sdiff S M
  change k + P.card = w at hChoose
  have hMarks := card_sdiff_add_card_inter M S
  rw [inter_comm M S] at hMarks
  change U.card + k = M.card at hMarks
  rw [hM] at hMarks
  have hMarkShort : U.card ≤ ∑ z ∈ U, shortage z := by
    calc
      U.card = ∑ _z ∈ U, (1 : ℕ) := by simp
      _ ≤ ∑ z ∈ U, shortage z := by
        apply sum_le_sum
        intro z hz
        have hzM : z ∈ M := (mem_sdiff.mp hz).1
        have hContact : bareContacts G S z ≤ 1 := by
          exact (card_le_card (filter_subset_filter _ inter_subset_right)).trans (hMarkDegree z hzM)
        dsimp [shortage]
        omega
  have hDBase : w - k ≤ d := by
    have hP : P.card = w - k := by omega
    calc
      w - k = P.card := hP.symm
      _ = ∑ _z ∈ P, (1 : ℕ) := by simp
      _ ≤ ∑ z ∈ P, deficit z := by
        apply sum_le_sum
        intro z hz
        have hzNM : z ∈ H \ M := mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hz).1).2,
          (mem_sdiff.mp hz).2⟩
        have hc := hNonmark z hzNM
        dsimp [deficit]
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (show P ⊆ S from sdiff_subset) (fun _ _ _ => Nat.zero_le _)
  have hSBase : 3 - k ≤ s := by
    have hU := hMarkShort
    have hSubset : U ⊆ (H \ S).erase x := by
      intro z hz
      have hzM := (mem_sdiff.mp hz).1
      have hzH := hMH hzM
      have hzNotS := (mem_sdiff.mp hz).2
      exact mem_erase.mpr ⟨by
        intro hzx
        subst z
        exact hxM hzM, mem_sdiff.mpr ⟨hzH, hzNotS⟩⟩
    have hSumSub := sum_le_sum_of_subset_of_nonneg (f := shortage) hSubset (fun _ _ _ => Nat.zero_le _)
    omega
  have hGradeCap : grade + k ≤ 10 * w := by
    have hMarkCap : (∑ z ∈ S ∩ M, bareDegree G z) ≤ 9 * k := by
      simpa [Nat.mul_comm] using (sum_le_sum fun z hz => hMarkGrade z (mem_inter.mp hz).2 :
        (∑ z ∈ S ∩ M, bareDegree G z) ≤ ∑ _z ∈ S ∩ M, 9)
    have hNonmarkCap : (∑ z ∈ P, bareDegree G z) ≤ 10 * P.card := by
      simpa [Nat.mul_comm] using (sum_le_sum fun z hz =>
        hHigh z (mem_inter.mp (mem_sdiff.mp hz).1).2 :
          (∑ z ∈ P, bareDegree G z) ≤ ∑ _z ∈ P, 10)
    have hSplit := sum_sdiff (f := bareDegree G) (show S ∩ M ⊆ S from inter_subset_left)
    rw [sdiff_inter_self_left] at hSplit
    change (∑ z ∈ P, bareDegree G z) + (∑ z ∈ S ∩ M, bareDegree G z) = grade at hSplit
    omega
  have hArithmetic := three_mark_ten_seven_arithmetic hmBound hpBound hpOld hWidth
    (by
      constructor
      · intro h0
        simpa [h0] using hRaw'
      constructor
      · intro h1
        simpa [h1] using hRaw'
      · intro h2
        simpa [h2] using hRaw') hGradeCap hMarked' hDBase hSBase
  rcases hArithmetic with ⟨hm, hw, hp, hk, hExact⟩
  have hFull : (K ∩ H).card = (I ∩ H).card + 2 * m := by
    change w = (I ∩ H).card + 2 * m
    rw [hw, hOldHigh, hm]
  have hRetained := enlargement_chain_of_full_high_gain hChain.toEnlargementChain hFull
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hm
  · exact hw
  · intro z hz
    exact hRetained.1 hz
  · exact hk
  · intro hk2
    change k = 2 at hk2
    have hExact' := hExact hk2
    refine ⟨?_, ?_, ?_⟩
    · have hPCard : P.card = 5 := by omega
      have hMarkDeficit : (∑ z ∈ S ∩ M, deficit z) = 0 := by
        apply sum_eq_zero
        intro z hz
        simp [deficit, hMarkSpokes z (mem_inter.mp hz).2]
      have hSplit := sum_sdiff (f := deficit) (show S ∩ M ⊆ S from inter_subset_left)
      rw [sdiff_inter_self_left] at hSplit
      change (∑ z ∈ P, deficit z) + (∑ z ∈ S ∩ M, deficit z) = d at hSplit
      have hDsum := hExact'.1
      rw [hMarkDeficit, hDsum] at hSplit
      simpa [deficit] using hSplit
    · have hSExact := hExact'.2
      have hUCard : U.card = 1 := by omega
      have hSubset : U ⊆ (H \ S).erase x := by
        intro z hz
        have hzM := (mem_sdiff.mp hz).1
        exact mem_erase.mpr ⟨by
          intro hzx
          subst z
          exact hxM hzM, mem_sdiff.mpr ⟨hMH hzM, (mem_sdiff.mp hz).2⟩⟩
      have hSumSub := sum_le_sum_of_subset_of_nonneg (f := shortage) hSubset (fun _ _ _ => Nat.zero_le _)
      have hUSum : (∑ z ∈ U, shortage z) = 1 := by
        have hTotal : (∑ z ∈ (H \ S).erase x, shortage z) = 1 := by
          simpa [s] using hSExact
        have hLower := hMarkShort
        omega
      exact hUSum
    · have hUCard : U.card = 1 := by omega
      have hSubset : U ⊆ (H \ S).erase x := by
        intro z hz
        have hzM := (mem_sdiff.mp hz).1
        exact mem_erase.mpr ⟨by
          intro hzx
          subst z
          exact hxM hzM, mem_sdiff.mpr ⟨hMH hzM, (mem_sdiff.mp hz).2⟩⟩
      have hSExact := hExact'.2
      have hUSum : (∑ z ∈ U, shortage z) = 1 := by
        have hSumSub := sum_le_sum_of_subset_of_nonneg (f := shortage) hSubset (fun _ _ _ => Nat.zero_le _)
        have hTotal : (∑ z ∈ (H \ S).erase x, shortage z) = 1 := by
          simpa [s] using hSExact
        have hLower := hMarkShort
        omega
      have hRemainder : ((H \ S).erase x \ U) =
          (H \ S) \ (M ∪ {x}) := by
        ext z
        simp only [mem_sdiff, mem_erase, mem_union, mem_singleton, U]
        tauto
      have hSplit := sum_sdiff (f := shortage) hSubset
      rw [hRemainder] at hSplit
      have hTotal : (∑ z ∈ (H \ S).erase x, shortage z) = 1 := by
        simpa [s] using hSExact
      have hEq : (∑ z ∈ (H \ S) \ (M ∪ {x}), shortage z) + 1 = 1 := by
        calc
          (∑ z ∈ (H \ S) \ (M ∪ {x}), shortage z) + 1 =
              (∑ z ∈ (H \ S) \ (M ∪ {x}), shortage z) +
                (∑ z ∈ U, shortage z) := by rw [hUSum]
          _ = ∑ z ∈ (H \ S).erase x, shortage z := hSplit
          _ = 1 := hTotal
      have hZero : (∑ z ∈ (H \ S) \ (M ∪ {x}), shortage z) = 0 := by omega
      simpa [shortage, S] using hZero

end Erdos151.Order67
