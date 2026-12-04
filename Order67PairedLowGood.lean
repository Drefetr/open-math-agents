import Order67TenSevenDomination
import Order67HighRowProjection

/-! Low-goodness and centered rank arithmetic for paired two-mark types. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- A bare `(10,6)` center is low-good under the order-67 local floors. -/
theorem paired_d_low_good
    {I H : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ H) (hI : I.card = 10) (hWidth : (I ∩ H).card ≤ 4)
    (hOld : ∀ z, z ∈ I ↔ Bare G x z)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hMax : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 12)
    (hFloor : ∀ S : Finset (Fin n), G.IsIndepSet S → OrdinaryLocal G S →
      (S.card = 11 ∨ S.card = 12) →
      10 * S.card - 36 ≤ ∑ z ∈ univ \ S, min (bareContacts G S z) 2) :
    ∀ y, y ∉ H → G.Adj x y → Bare G x y :=
  bare_ten_four_highs_low_good hx hI hWidth hOld hHigh hLow hMax hFloor

/-- The raw floor excludes orders ten and eleven for a `(9,7)` center
whose bare neighborhood has two old highs; order twelve forces width six
and selected grade at least 58. -/
theorem paired_r_raw_rank_arithmetic
    {m w grade : Nat}
    (hm : 1 ≤ m) (hm3 : m ≤ 3)
    (hWidth : w ≤ 2 + 2 * (m - 1))
    (hRaw : (if m = 1 then 63 else if m = 2 then 74 else 84) + (9 - m - 2) ≤
      5 * (9 + m - w) + grade)
    (hGrade : grade ≤ 10 * w) :
    m = 3 ∧ w = 6 ∧ 58 ≤ grade := by
  have hmCases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hmCases with h1 | h2 | h3
  · subst m
    simp at hRaw
    omega
  · subst m
    simp at hRaw
    omega
  · subst m
    simp at hRaw
    constructor
    · rfl
    constructor <;> omega

/-- A width-six order-twelve `(9,7)` row violates the marked budget if it
has grade at least 58, at most one of the adjacent marks is selected, and
its spoke deficit/omitted-mark shortage costs have the stated lower bounds. -/
theorem paired_r_marked_rank_arithmetic
    {p q d s : Nat}
    (hp : p ≤ 2) (_hq : q ≤ 1)
    (hd : 9 ≤ d) (hs : 1 ≤ s)
    (hMarked : 84 + (6 - p) + d + s ≤ 94) : False := by
  omega

/-- In a width-six row of grade at least 58, at most one mark is selected,
so the selected nonmarks and grade-ten vertices force at least nine deficit
units. An omitted paired mark contributes one shortage unit. -/
theorem paired_r_row_cost_lower
    {S H M : Finset (Fin n)} {x : Fin n}
    (hS : S.card = 6) (hSsub : S ⊆ H) (hM : M.card = 2) (hMH : M ⊆ H)
    (hX : x ∈ H \ M) (hSelected : (S ∩ M).card ≤ 1)
    (hGrade : 58 ≤ ∑ z ∈ S, bareDegree G z)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hMarkGrade : ∀ z ∈ M, bareDegree G z = 9)
    (hMarkDegree : ∀ z ∈ M, bareContacts G H z ≤ 1)
    (hNonmark : ∀ z ∈ H \ M, bareContacts G (univ \ H) z ≤ 7)
    (hNoT : ∀ z ∈ H \ M, bareDegree G z = 10 →
      bareContacts G (univ \ H) z ≤ 6) :
    9 ≤ (∑ z ∈ S, (8 - bareContacts G (univ \ H) z)) ∧
      1 ≤ (∑ z ∈ (H \ S).erase x, (2 - bareContacts G S z)) := by
  classical
  let Q := S.filter (fun z => bareDegree G z = 10)
  let deficit := fun z => 8 - bareContacts G (univ \ H) z
  let shortage := fun z => 2 - bareContacts G S z
  have hQSub : Q ⊆ S \ M := by
    intro z hz
    have hzS := (mem_filter.mp hz).1
    have hzTen := (mem_filter.mp hz).2
    refine mem_sdiff.mpr ⟨hzS, ?_⟩
    intro hzM
    have hzNine := hMarkGrade z hzM
    rw [hzNine] at hzTen
    omega
  have hGradeBound : (∑ z ∈ S, bareDegree G z) ≤ 9 * S.card + Q.card := by
    have hPoint (z : Fin n) (hz : z ∈ S) :
        bareDegree G z ≤ 9 + if z ∈ Q then 1 else 0 := by
      by_cases hzTen : bareDegree G z = 10
      · have hzQ : z ∈ Q := mem_filter.mpr ⟨hz, hzTen⟩
        simp [hzQ, hzTen]
      · have hzBound := hHigh z (hSsub hz)
        have hzNotQ : z ∉ Q := fun h => hzTen (mem_filter.mp h).2
        simp [hzNotQ]
        omega
    calc
      _ ≤ ∑ z ∈ S, (9 + if z ∈ Q then 1 else 0) := sum_le_sum (fun z hz => hPoint z hz)
      _ = 9 * S.card + Q.card := by
        rw [sum_add_distrib]
        have hIndicator : (∑ z ∈ S, if z ∈ Q then (1 : Nat) else 0) = Q.card := by
          rw [← sum_filter]
          have hFilter : S.filter (fun z => z ∈ Q) = Q := by
            ext z
            simp only [mem_filter]
            constructor
            · rintro ⟨hzS, hzQ⟩
              exact hzQ
            · intro hzQ
              exact ⟨(mem_sdiff.mp (hQSub hzQ)).1, hzQ⟩
          rw [hFilter]
          simp
        rw [hIndicator]
        simp [Nat.mul_comm]
  have hQCount : 4 ≤ Q.card := by
    have h := hGradeBound
    rw [hS] at h
    omega
  have hNonmarkCount : 5 ≤ (S \ M).card := by
    have hParts := card_sdiff_add_card_inter S M
    rw [hS] at hParts
    omega
  have hDeficit : 9 ≤ ∑ z ∈ S, deficit z := by
    have hPoint (z : Fin n) (hz : z ∈ S \ M) :
        1 + (if z ∈ Q then 1 else 0) ≤ deficit z := by
      have hzH : z ∈ H := hSsub (mem_sdiff.mp hz).1
      have hzNM := mem_sdiff.mpr ⟨hzH, (mem_sdiff.mp hz).2⟩
      have hc := hNonmark z hzNM
      by_cases hzTen : bareDegree G z = 10
      · have hcTen := hNoT z hzNM hzTen
        have hzQ : z ∈ Q := mem_filter.mpr ⟨(mem_sdiff.mp hz).1, hzTen⟩
        simp [hzQ, deficit]
        omega
      · have hzQ : z ∉ Q := by
          intro hzQ
          exact hzTen (mem_filter.mp hzQ).2
        simp [hzQ, deficit]
        omega
    have hPointSum := sum_le_sum hPoint
    have hIndicator : (∑ z ∈ S \ M, if z ∈ Q then (1 : Nat) else 0) = Q.card := by
      rw [← sum_filter]
      have hFilter : (S \ M).filter (fun z => z ∈ Q) = Q := by
        ext z
        simp only [mem_filter]
        constructor
        · rintro ⟨_, hzQ⟩
          exact hzQ
        · intro hzQ
          exact ⟨hQSub hzQ, hzQ⟩
      rw [hFilter]
      simp
    have hCard : (∑ _z ∈ S \ M, (1 : Nat)) = (S \ M).card := by simp
    have hSubset := sum_le_sum_of_subset_of_nonneg (f := deficit)
      (show S \ M ⊆ S from sdiff_subset) (fun _ _ _ => Nat.zero_le _)
    have hDPart : 9 ≤ ∑ z ∈ S \ M, deficit z := by
      have hCount : 9 ≤ (S \ M).card + Q.card := by omega
      have hSum : (∑ z ∈ S \ M, (1 + if z ∈ Q then (1 : Nat) else 0)) =
          (S \ M).card + Q.card := by
        rw [sum_add_distrib, hCard, hIndicator]
      have hCountSum : 9 ≤ ∑ z ∈ S \ M, (1 + if z ∈ Q then (1 : Nat) else 0) := by
        rw [hSum]
        exact hCount
      exact hCountSum.trans hPointSum
    exact hDPart.trans hSubset
  have hOmitted : ∃ z ∈ M \ S, z ≠ x := by
    have hParts := card_sdiff_add_card_inter M S
    rw [inter_comm M S, hM] at hParts
    have hPos : 0 < (M \ S).card := by omega
    obtain ⟨z, hz⟩ := card_pos.mp hPos
    refine ⟨z, hz, ?_⟩
    intro hzx
    subst z
    exact (mem_sdiff.mp hX).2 (mem_sdiff.mp hz).1
  have hShortage : 1 ≤ ∑ z ∈ (H \ S).erase x, shortage z := by
    obtain ⟨z, hzMS, hzx⟩ := hOmitted
    have hzH : z ∈ H := hMH (mem_sdiff.mp hzMS).1
    have hzOmit : z ∈ H \ S := mem_sdiff.mpr ⟨hzH, (mem_sdiff.mp hzMS).2⟩
    have hzErase : z ∈ (H \ S).erase x := mem_erase.mpr ⟨hzx, hzOmit⟩
    have hContacts : bareContacts G S z ≤ 1 := by
      have hSub : S.filter (Bare G z) ⊆ H.filter (Bare G z) :=
        filter_subset_filter _ hSsub
      have hCard := card_le_card hSub
      simpa [bareContacts] using le_trans hCard (hMarkDegree z (mem_sdiff.mp hzMS).1)
    have hSingle := single_le_sum (f := shortage) (fun _ _ => Nat.zero_le _) hzErase
    dsimp [shortage] at hSingle
    have hPoint : 1 ≤ shortage z := by dsimp [shortage]; omega
    exact hPoint.trans hSingle
  exact ⟨hDeficit, hShortage⟩

/-- A seven-spoke ninth is low-good in the paired-mark branch.
An ordinary nonbare low append leads to a width-six terminal whose
deficit and shortage exceed its marked budget. -/
theorem paired_r_low_good
    {I H M : Finset (Fin n)} {x : Fin n}
    (hH : H.card = 14) (hM : M.card = 2) (hMH : M ⊆ H) (hX : x ∈ H \ M)
    (hI : I.card = 9) (hOldHigh : (I ∩ H).card = 2)
    (hOld : ∀ z, z ∈ I ↔ Bare G x z)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hMarkGrade : ∀ z ∈ M, bareDegree G z = 9)
    (hMarkDegree : ∀ z ∈ M, bareContacts G H z ≤ 1)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hNonmark : ∀ z ∈ H \ M, bareContacts G (univ \ H) z ≤ 7)
    (hNoT : ∀ z ∈ H \ M, bareDegree G z = 10 → bareContacts G (univ \ H) z ≤ 6)
    (hMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hSelected : ∀ K : Finset (Fin n), G.IsIndepSet K → ((K ∩ H) ∩ M).card ≤ 1)
    (hFloor : ∀ K : Finset (Fin n), G.IsIndepSet K → OrdinaryLocal G K →
      (K.card = 10 → 63 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 11 → 74 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 12 → 84 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2)) :
    ∀ y, y ∉ H → G.Adj x y → Bare G x y := by
  classical
  intro y hyLow hxy
  by_contra hyNot
  have hyI : y ∉ I := fun hy => hyNot ((hOld y).mp hy)
  have hAppendInd : G.IsIndepSet ((insert y I : Finset (Fin n)) : Set (Fin n)) := by
    intro u hu v hv hne huv
    simp only [mem_coe] at hu hv
    rcases mem_insert.mp hu with huy | hu <;> rcases mem_insert.mp hv with hvy | hv
    · exact hne (huy.trans hvy.symm)
    · exact ((hOld v).mp hv).2 ⟨y, hxy.symm, huy ▸ huv⟩
    · exact ((hOld u).mp hu).2 ⟨y, hxy.symm, hvy ▸ huv.symm⟩
    · exact ((hOld u).mp hu).2 ⟨v, ((hOld v).mp hv).1.symm, huv.symm⟩
  have hAppend : OrdinaryEnlargementStep G I (insert y I) := by
    have hEmpty : I \ insert y I = ∅ :=
      sdiff_eq_empty_iff_subset.mpr (subset_insert y I)
    refine ⟨card_insert_of_notMem hyI, by simp [hEmpty], ?_⟩
    intro v hv
    simp [hEmpty] at hv
  obtain ⟨K, k, hInd, hLocal, hRest⟩ :=
    exists_ordinary_local_after_adjacency_enlargements hAppendInd
  have hChain : OrdinaryEnlargementChain G I K (k + 1) := .step hAppend hRest
  let S := K ∩ H
  let p := ((I ∩ H) ∩ K).card
  let grade := ∑ z ∈ S, bareDegree G z
  let d := ∑ z ∈ S, (8 - bareContacts G (univ \ H) z)
  let s := ∑ z ∈ (H \ S).erase x, (2 - bareContacts G S z)
  have hSize := (enlargement_chain_bounds hChain.toEnlargementChain).1
  rw [hI] at hSize
  have hKMax := hMax K hInd
  have hm : k + 1 ≤ 3 := by omega
  have hLH : insert y I ∩ H = I ∩ H := by
    ext z
    simp only [mem_inter, mem_insert]
    by_cases hzy : z = y
    · simp [hzy, hyLow]
    · simp [hzy]
  have hWidth : S.card ≤ 2 + 2 * ((k + 1) - 1) := by
    have h := enlargement_chain_high_count (H := H) hRest.toEnlargementChain
    rw [hLH, hOldHigh] at h
    change S.card + _ ≤ _ at h
    omega
  have hIWidths := card_inter_add_card_sdiff K H
  change S.card + (K \ H).card = K.card at hIWidths
  have hKLow : (K \ H).card = 9 + (k + 1) - S.card := by omega
  have hF : (if k + 1 = 1 then 63 else if k + 1 = 2 then 74 else 84) ≤
      ∑ z ∈ univ \ K, min (bareContacts G K z) 2 := by
    obtain ⟨h10, h11, h12⟩ := hFloor K hInd hLocal
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl | rfl
    · simpa using h10 (by omega)
    · simpa using h11 (by omega)
    · simpa using h12 (by omega)
  obtain ⟨_, _, _, _, hRaw, hMarked⟩ :=
    terminal_high_row_budgets (mem_sdiff.mp hX).1 hH (by omega : k + 1 < I.card)
      (fun z hz => (hOld z).mp hz) hInd hChain hLow hSpokes hF
  change (if k + 1 = 1 then 63 else if k + 1 = 2 then 74 else 84) +
    (I.card - (k + 1) - 2) + _ ≤ 5 * (K \ H).card + grade at hRaw
  have hRaw' := (Nat.le_add_right _ _).trans hRaw
  rw [hI, hKLow] at hRaw'
  have hGrade : grade ≤ 10 * S.card := by
    calc
      grade ≤ ∑ _z ∈ S, (10 : Nat) := sum_le_sum
        (fun z hz => hHigh z (mem_inter.mp hz).2)
      _ = _ := by simp [Nat.mul_comm]
  obtain ⟨hmEq, hSix, hGradeMinimum⟩ :=
    paired_r_raw_rank_arithmetic (by omega) hm hWidth hRaw' hGrade
  have hPick : (S ∩ M).card ≤ 1 := hSelected K hInd
  obtain ⟨hd, hs⟩ := paired_r_row_cost_lower hSix inter_subset_right hM hMH hX
    hPick hGradeMinimum hHigh hMarkGrade hMarkDegree hNonmark hNoT
  have hP : p ≤ 2 := by
    have h := card_le_card (show (I ∩ H) ∩ K ⊆ I ∩ H from inter_subset_left)
    simpa [p, hOldHigh] using h
  change (if k + 1 = 1 then 63 else if k + 1 = 2 then 74 else 84) +
    (I.card - (k + 1) - p) + d + s ≤ 5 * K.card + 28 + S.card at hMarked
  have hK12 : K.card = 12 := by omega
  have hBudget : 84 + (6 - p) + d + s ≤ 94 := by
    simpa [hmEq, hI, hK12, hSix] using hMarked
  exact paired_r_marked_rank_arithmetic hP hPick hd hs hBudget

end Erdos151.Order67
