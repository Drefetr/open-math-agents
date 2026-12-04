import Order67HighRowProjection

/-! No terminal is possible from a bare (10,6) high with two marks. -/

set_option maxHeartbeats 1000000

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private theorem paired_d_terminal_arithmetic
    {m p w k grade d s : ℕ}
    (hm : m ≤ 2) (hp : p ≤ 4) (hpOld : 4 ≤ p + m)
    (hWidth : w ≤ p + 2 * m)
    (hFloor : (m = 0 → 71 ≤ 5 * (10 - w) + grade) ∧
      (m = 1 → 81 ≤ 5 * (11 - w) + grade) ∧
      (m = 2 → 90 ≤ 5 * (12 - w) + grade))
    (hGrade : grade ≤ 10 * w)
    (hMarked : (if m = 0 then 63 else if m = 1 then 74 else 84) +
      (10 - m - p) + d + s ≤ 5 * (10 + m) + 28 + w)
    (hk : k ≤ 1) (hD : 2 * (w - k) ≤ d) (hS : 2 - k ≤ s) : False := by
  have hmCases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hmCases with h0 | h1 | h2
  · have hRaw := hFloor.1 h0
    subst m
    have hW : w ≤ 4 := by omega
    omega
  · have hRaw := hFloor.2.1 h1
    subst m
    have hW : w = 6 := by omega
    have hBudget := hMarked
    simp at hBudget
    omega
  · have hRaw := hFloor.2.2 h2
    subst m
    have hW : 6 ≤ w := by omega
    have hBudget := hMarked
    simp at hBudget
    omega

/-- If two adjacent eight-spoke marks have at most one selected, no
terminal can be reached from a bare (10,6) high when every other high has at
most six outside spokes. -/
theorem paired_d_terminal_impossible
    {I K H M : Finset (Fin n)} {x : Fin n} {m : ℕ}
    (hH : H.card = 14) (hM : M.card = 2) (hMH : M ⊆ H)
    (hx : x ∈ H) (hxM : x ∉ M)
    (hI : I.card = 10) (hILow : (I \ H).card = 6)
    (hOld : ∀ z ∈ I, Bare G x z)
    (hChain : OrdinaryEnlargementChain G I K m)
    (hInd : G.IsIndepSet K) (hMax : K.card ≤ 12)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hMarkDegree : ∀ z ∈ M, bareContacts G H z ≤ 1)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hNonmark : ∀ z ∈ H \ M, bareContacts G (univ \ H) z ≤ 6)
    (hSelected : ((K ∩ H) ∩ M).card ≤ 1)
    (hFloor : (K.card = 10 → 63 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 11 → 74 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 12 → 84 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2)) :
    False := by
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
  have hOldHigh : (I ∩ H).card = 4 := by
    have hh := card_inter_add_card_sdiff I H
    omega
  have hpBound : p ≤ 4 := (card_le_card inter_subset_left).trans hOldHigh.le
  have hpOld : 4 ≤ p + m := by
    have hLost := card_sdiff_add_card_inter (I ∩ H) K
    have hLostBound : ((I ∩ H) \ K).card ≤ m :=
      (card_le_card (sdiff_subset_sdiff_left K inter_subset_left)).trans
        (enlargement_chain_bounds hChain.toEnlargementChain).2.1
    change ((I ∩ H) \ K).card + p = (I ∩ H).card at hLost
    omega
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
  have hParts := card_inter_add_card_sdiff K H
  change w + (K \ H).card = K.card at hParts
  have hLowCount : (K \ H).card = 10 + m - w := by omega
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
  have hGrade : grade ≤ 10 * w := by
    dsimp [grade]
    simpa [Nat.mul_comm] using
      (sum_le_sum fun z hz => hHigh z (mem_inter.mp hz).2 :
        (∑ z ∈ S, bareDegree G z) ≤ ∑ _z ∈ S, 10)
  have hMarks := card_sdiff_add_card_inter M S
  rw [inter_comm M S] at hMarks
  change U.card + k = M.card at hMarks
  have hk : k ≤ 1 := by
    change (K ∩ H ∩ M).card ≤ 1 at hSelected
    exact hSelected
  have hChoose := card_inter_add_card_sdiff S M
  change k + P.card = w at hChoose
  have hDeficit : 2 * (w - k) ≤ d := by
    have hP : P.card = w - k := by omega
    calc
      2 * (w - k) = ∑ _z ∈ P, (2 : ℕ) := by simp [hP]; omega
      _ ≤ ∑ z ∈ P, deficit z := by
        apply sum_le_sum
        intro z hz
        have hzNM : z ∈ H \ M :=
          mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hz).1).2, (mem_sdiff.mp hz).2⟩
        have hc := hNonmark z hzNM
        dsimp [deficit]
        omega
      _ ≤ d := sum_le_sum_of_subset_of_nonneg (show P ⊆ S from sdiff_subset) (fun _ _ _ => Nat.zero_le _)
  have hShortage : 2 - k ≤ s := by
    have hUM : U.card = 2 - k := by omega
    have hSubset : U ⊆ (H \ S).erase x := by
      intro z hz
      have hzM := (mem_sdiff.mp hz).1
      exact mem_erase.mpr ⟨by
        intro hzx
        subst z
        exact hxM hzM, mem_sdiff.mpr ⟨hMH hzM, (mem_sdiff.mp hz).2⟩⟩
    have hMarkShort : U.card ≤ ∑ z ∈ U, shortage z := by
      calc
        U.card = ∑ _z ∈ U, (1 : ℕ) := by simp
        _ ≤ ∑ z ∈ U, shortage z := by
          apply sum_le_sum
          intro z hz
          have hzM := (mem_sdiff.mp hz).1
          have hc : bareContacts G S z ≤ 1 :=
            (card_le_card (filter_subset_filter _ inter_subset_right)).trans (hMarkDegree z hzM)
          dsimp [shortage]
          omega
    have hSumSub := sum_le_sum_of_subset_of_nonneg (f := shortage) hSubset
      (fun _ _ _ => Nat.zero_le _)
    have hSumSubS : (∑ z ∈ U, shortage z) ≤ s := by simpa [s] using hSumSub
    omega
  have hFloorCases :
      (m = 0 → 71 ≤ 5 * (10 - w) + grade) ∧
      (m = 1 → 81 ≤ 5 * (11 - w) + grade) ∧
      (m = 2 → 90 ≤ 5 * (12 - w) + grade) := by
    constructor
    · intro h0
      simpa [h0] using hRaw'
    constructor
    · intro h1
      simpa [h1] using hRaw'
    · intro h2
      simpa [h2] using hRaw'
  exact paired_d_terminal_arithmetic hmBound hpBound hpOld hWidth hFloorCases
    hGrade hMarked' hk hDeficit hShortage

end Erdos151.Order67
