import Order67HighRowProjection

/-! Terminal ranks at bare `(10,6)` centers with isolated marks. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- The arithmetic for a `(10,6)` center has two XI profiles and a single
XII width. Here `w` counts selected highs, `p` retained old highs,
`z` selected isolates, `q` selected grade tens, `g` selected high grade,
`d` selected spoke deficit, and `s` omitted high shortage. -/
theorem isolated_d_terminal_arithmetic {m w p z q g d s : Nat}
    (hm : m ≤ 2) (hp : p ≤ 4) (hw : w ≤ p + 2 * m)
    (hz : z ≤ 2) (hCounts : z + q ≤ w)
    (hGrade : g + 2 * z ≤ 10 * w) (hTens : g + z ≤ 9 * w + q)
    (hDeficit : w + q ≤ d + z) (hShortage : 2 * (2 - z) ≤ s)
    (hRaw : (if m = 0 then 63 else if m = 1 then 74 else 84) + (10 - m - 2) ≤
      5 * (10 + m - w) + g)
    (hMarked : (if m = 0 then 63 else if m = 1 then 74 else 84) +
      (10 - m - p) + d + s ≤ 5 * (10 + m) + 28 + w) :
    (m = 1 ∧ w = 6 ∧ p = 4 ∧ g = 56 ∧
      ((z = 1 ∧ q = 3 ∧ d = 8 ∧ s = 2) ∨ (z = 2 ∧ q = 4 ∧ d + s ≤ 10))) ∨
    (m = 2 ∧ w = 8 ∧ p = 4 ∧ z = 2 ∧ 70 ≤ g ∧ d + s ≤ 8) := by
  have hMoves : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hMoves with rfl | rfl | rfl
  · simp at hRaw
    omega
  · simp at hRaw hMarked
    have hWidth : w = 6 := by omega
    have hPeer : z = 1 ∨ z = 2 := by omega
    left
    refine ⟨rfl, hWidth, by omega, by omega, ?_⟩
    rcases hPeer with hOne | hTwo
    · left
      exact ⟨hOne, by omega, by omega, by omega⟩
    · right
      exact ⟨hTwo, by omega, by omega⟩
  · simp at hRaw hMarked
    have hWidth : w = 6 ∨ w = 7 ∨ w = 8 := by omega
    have hEight : w = 8 := by
      rcases hWidth with hSix | hSeven | hEight
      · omega
      · omega
      · exact hEight
    right
    exact ⟨rfl, hEight, by omega, by omega, by omega, by omega⟩

variable {n : Nat} {G : SimpleGraph (Fin n)}

private theorem isolated_selected_high_budgets {S H M : Finset (Fin n)}
    (hSH : S ⊆ H)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hMark : ∀ v ∈ M, bareDegree G v = 8)
    (hNonmark : ∀ v ∈ H \ M, bareContacts G (univ \ H) v ≤ 7)
    (hNoT : ∀ v ∈ H \ M, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 6) :
    let z := (S ∩ M).card
    let q := (S.filter fun v => bareDegree G v = 10).card
    let g := ∑ v ∈ S, bareDegree G v
    let d := ∑ v ∈ S, (8 - bareContacts G (univ \ H) v)
    z + q ≤ S.card ∧ g + 2 * z ≤ 10 * S.card ∧
      g + z ≤ 9 * S.card + q ∧ S.card + q ≤ d + z := by
  classical
  dsimp only
  let mark (v : Fin n) : Nat := if v ∈ M then 1 else 0
  let ten (v : Fin n) : Nat := if bareDegree G v = 10 then 1 else 0
  let deficit (v : Fin n) := 8 - bareContacts G (univ \ H) v
  have hZ : (∑ v ∈ S, mark v) = (S ∩ M).card := by
    simp [mark]
  have hQ : (∑ v ∈ S, ten v) = (S.filter fun v => bareDegree G v = 10).card := by
    simp [ten, sum_boole]
  have hPoint (v : Fin n) (hv : v ∈ S) :
      mark v + ten v ≤ 1 ∧ bareDegree G v + 2 * mark v ≤ 10 ∧
      bareDegree G v + mark v ≤ 9 + ten v ∧ 1 + ten v ≤ deficit v + mark v := by
    have hGrade := hHigh v (hSH hv)
    by_cases hvM : v ∈ M
    · simp [mark, ten, deficit, hvM, hMark v hvM]
    · have hvN : v ∈ H \ M := mem_sdiff.mpr ⟨hSH hv, hvM⟩
      have hSpokes := hNonmark v hvN
      by_cases hTen : bareDegree G v = 10
      · have hC := hNoT v hvN hTen
        simp [mark, ten, deficit, hvM, hTen]
        omega
      · simp [mark, ten, deficit, hvM, hTen]
        omega
  have hCount := sum_le_sum fun v hv => (hPoint v hv).1
  have hGrade := sum_le_sum fun v hv => (hPoint v hv).2.1
  have hTens := sum_le_sum fun v hv => (hPoint v hv).2.2.1
  have hDeficit := sum_le_sum fun v hv => (hPoint v hv).2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [sum_add_distrib, hZ, hQ] using hCount
  · rw [sum_add_distrib, ← mul_sum, hZ] at hGrade
    simpa [Nat.mul_comm] using hGrade
  · simpa [sum_add_distrib, hZ, hQ, Nat.mul_comm] using hTens
  · simpa [sum_add_distrib, hZ, hQ, deficit] using hDeficit

private theorem isolated_d_terminal_budgets {I K H M : Finset (Fin n)} {x : Fin n} {m : Nat}
    (hH : H.card = 14) (hMH : M ⊆ H) (hx : x ∈ H \ M)
    (hI : I.card = 10) (hOldHigh : (I ∩ H).card = 4)
    (hOld : ∀ v ∈ I, Bare G x v)
    (hChain : OrdinaryEnlargementChain G I K m) (hInd : G.IsIndepSet K)
    (hMax : K.card ≤ 12)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 8)
    (hMark : ∀ v ∈ M, bareDegree G v = 8)
    (hIsolate : ∀ v ∈ M, bareContacts G H v = 0)
    (hNonmark : ∀ v ∈ H \ M, bareContacts G (univ \ H) v ≤ 7)
    (hNoT : ∀ v ∈ H \ M, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 6)
    (hFloor : let effective := ∑ v ∈ univ \ K, min (bareContacts G K v) 2
      (K.card = 10 → 63 ≤ effective) ∧ (K.card = 11 → 74 ≤ effective) ∧
        (K.card = 12 → 84 ≤ effective)) :
    let S := K ∩ H
    let p := ((I ∩ H) ∩ K).card
    let z := (S ∩ M).card
    let q := (S.filter fun v => bareDegree G v = 10).card
    let g := ∑ v ∈ S, bareDegree G v
    let d := ∑ v ∈ S, (8 - bareContacts G (univ \ H) v)
    let s := ∑ v ∈ (H \ S).erase x, (2 - bareContacts G S v)
    let F := if m = 0 then 63 else if m = 1 then 74 else 84
    m ≤ 2 ∧ p ≤ 4 ∧ S.card ≤ p + 2 * m ∧ z ≤ M.card ∧
      z + q ≤ S.card ∧ g + 2 * z ≤ 10 * S.card ∧ g + z ≤ 9 * S.card + q ∧
      S.card + q ≤ d + z ∧ 2 * (M.card - z) ≤ s ∧
      F + (10 - m - 2) ≤ 5 * (10 + m - S.card) + g ∧
      F + (10 - m - p) + d + s ≤ 5 * (10 + m) + 28 + S.card := by
  classical
  dsimp only
  let S := K ∩ H
  let p := ((I ∩ H) ∩ K).card
  have hSize := (enlargement_chain_bounds hChain.toEnlargementChain).1
  rw [hI] at hSize
  have hm : m ≤ 2 := by omega
  let F := if m = 0 then 63 else if m = 1 then 74 else 84
  have hF : F ≤ ∑ v ∈ univ \ K, min (bareContacts G K v) 2 := by
    obtain ⟨h10, h11, h12⟩ := hFloor
    have hMoves : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hMoves with rfl | rfl | rfl
    · simpa [F] using h10 (by omega)
    · simpa [F] using h11 (by omega)
    · simpa [F] using h12 (by omega)
  obtain ⟨_, _, _, hWidth, hRaw, hMarked⟩ :=
    terminal_high_row_budgets (mem_sdiff.mp hx).1 hH (by omega : m < I.card)
      hOld hInd hChain hLow hSpokes hF
  have hSH : S ⊆ H := inter_subset_right
  have hZ : (S ∩ M).card ≤ M.card := card_le_card inter_subset_right
  have hP : p ≤ 4 := by
    simpa [p, hOldHigh] using card_le_card (show (I ∩ H) ∩ K ⊆ I ∩ H from inter_subset_left)
  have hLowCard : (K \ H).card = 10 + m - S.card := by
    have hSplit : S.card + (K \ H).card = K.card := card_inter_add_card_sdiff K H
    omega
  have hOmitted : M \ S ⊆ (H \ S).erase x := by
    intro v hv
    obtain ⟨hvM, hvS⟩ := mem_sdiff.mp hv
    refine mem_erase.mpr ⟨?_, mem_sdiff.mpr ⟨hMH hvM, hvS⟩⟩
    intro he
    exact (mem_sdiff.mp hx).2 (he ▸ hvM)
  have hShortage : 2 * (M.card - (S ∩ M).card) ≤
      ∑ v ∈ (H \ S).erase x, (2 - bareContacts G S v) := by
    have hParts := card_sdiff_add_card_inter M S
    rw [inter_comm M S] at hParts
    have hCard : (M \ S).card = M.card - (S ∩ M).card := by omega
    calc
      _ = ∑ _v ∈ M \ S, (2 : Nat) := by simp [hCard, Nat.mul_comm]
      _ = ∑ v ∈ M \ S, (2 - bareContacts G S v) := by
        apply sum_congr rfl
        intro v hv
        have hMono : bareContacts G S v ≤ bareContacts G H v :=
          card_le_card (filter_subset_filter (Bare G v) hSH)
        have hZero : bareContacts G S v = 0 := by
          rw [hIsolate v (mem_sdiff.mp hv).1] at hMono
          omega
        simp [hZero]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hOmitted (fun _ _ _ => Nat.zero_le _)
  obtain ⟨hCounts, hGrade, hTens, hDeficit⟩ :=
    isolated_selected_high_budgets (G := G) hSH hHigh hMark hNonmark hNoT
  have hRaw' := (Nat.le_add_right _ _).trans hRaw
  rw [hI, hLowCard] at hRaw'
  rw [hI, hSize] at hMarked
  exact ⟨hm, hP, hWidth, hZ, hCounts, hGrade, hTens, hDeficit, hShortage, hRaw', hMarked⟩

/-- Two isolated marks give two XI profiles and one XII width. -/
theorem isolated_d_terminal_ranks {I K H M : Finset (Fin n)} {x : Fin n} {m : Nat}
    (hH : H.card = 14) (hM : M.card = 2) (hMH : M ⊆ H) (hx : x ∈ H \ M)
    (hI : I.card = 10) (hOldHigh : (I ∩ H).card = 4)
    (hOld : ∀ v ∈ I, Bare G x v)
    (hChain : OrdinaryEnlargementChain G I K m) (hInd : G.IsIndepSet K)
    (hMax : K.card ≤ 12)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 8)
    (hMark : ∀ v ∈ M, bareDegree G v = 8)
    (hIsolate : ∀ v ∈ M, bareContacts G H v = 0)
    (hNonmark : ∀ v ∈ H \ M, bareContacts G (univ \ H) v ≤ 7)
    (hNoT : ∀ v ∈ H \ M, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 6)
    (hFloor : let effective := ∑ v ∈ univ \ K, min (bareContacts G K v) 2
      (K.card = 10 → 63 ≤ effective) ∧ (K.card = 11 → 74 ≤ effective) ∧
        (K.card = 12 → 84 ≤ effective)) :
    let S := K ∩ H
    let p := ((I ∩ H) ∩ K).card
    let z := (S ∩ M).card
    let q := (S.filter fun v => bareDegree G v = 10).card
    let g := ∑ v ∈ S, bareDegree G v
    let d := ∑ v ∈ S, (8 - bareContacts G (univ \ H) v)
    let s := ∑ v ∈ (H \ S).erase x, (2 - bareContacts G S v)
    (m = 1 ∧ S.card = 6 ∧ p = 4 ∧ g = 56 ∧
      ((z = 1 ∧ q = 3 ∧ d = 8 ∧ s = 2) ∨ (z = 2 ∧ q = 4 ∧ d + s ≤ 10))) ∨
      (m = 2 ∧ S.card = 8 ∧ p = 4 ∧ z = 2 ∧ 70 ≤ g ∧ d + s ≤ 8) := by
  classical
  obtain ⟨hm, hp, hw, hz, hCount, hGrade, hTens, hDeficit, hShortage, hRaw, hMarked⟩ :=
    isolated_d_terminal_budgets hH hMH hx hI hOldHigh hOld hChain hInd hMax
      hHigh hLow hSpokes hMark hIsolate hNonmark hNoT hFloor
  rw [hM] at hz hShortage
  exact isolated_d_terminal_arithmetic hm hp hw hz hCount hGrade hTens hDeficit hShortage hRaw hMarked

/-- Under at most one isolated mark, every XII at a `(10,6)` center
chooses the mark when it exists. An XI omitting an existing mark is exact.
With no mark, a XII has zero selected deficit from seven and zero shortage. -/
theorem at_most_one_isolate_d_terminal_ranks
    {I K H M : Finset (Fin n)} {x : Fin n} {m : Nat}
    (hH : H.card = 14) (hM : M.card ≤ 1) (hMH : M ⊆ H) (hx : x ∈ H \ M)
    (hI : I.card = 10) (hOldHigh : (I ∩ H).card = 4)
    (hOld : ∀ v ∈ I, Bare G x v)
    (hChain : OrdinaryEnlargementChain G I K m) (hInd : G.IsIndepSet K)
    (hMax : K.card ≤ 12)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 8)
    (hMark : ∀ v ∈ M, bareDegree G v = 8)
    (hIsolate : ∀ v ∈ M, bareContacts G H v = 0)
    (hNonmark : ∀ v ∈ H \ M, bareContacts G (univ \ H) v ≤ 7)
    (hNoT : ∀ v ∈ H \ M, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 6)
    (hFloor : let effective := ∑ v ∈ univ \ K, min (bareContacts G K v) 2
      (K.card = 10 → 63 ≤ effective) ∧ (K.card = 11 → 74 ≤ effective) ∧
        (K.card = 12 → 84 ≤ effective)) :
    let S := K ∩ H
    let p := ((I ∩ H) ∩ K).card
    let z := (S ∩ M).card
    let q := (S.filter fun v => bareDegree G v = 10).card
    let g := ∑ v ∈ S, bareDegree G v
    let d := ∑ v ∈ S, (8 - bareContacts G (univ \ H) v)
    let s := ∑ v ∈ (H \ S).erase x, (2 - bareContacts G S v)
    p = 4 ∧
      ((m = 1 ∧ S.card = 6 ∧ 56 ≤ g ∧ d + s ≤ 10 ∧
          (z = 0 → 2 ≤ q) ∧
          (M.card = 1 → z = 0 → g = 56 ∧ q = 2 ∧ d = 8 ∧ s = 2)) ∨
        (m = 2 ∧ S.card = 8 ∧ z = M.card ∧ 70 ≤ g ∧ d + s ≤ 8 ∧
          (M.card = 0 → d = 8 ∧ s = 0))) := by
  classical
  obtain ⟨hm, hp, hw, hz, _, hGrade, hTens, hDeficit, hShortage, hRaw, hMarked⟩ :=
    isolated_d_terminal_budgets hH hMH hx hI hOldHigh hOld hChain hInd hMax
      hHigh hLow hSpokes hMark hIsolate hNonmark hNoT hFloor
  dsimp only at *
  have hMoves : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hMoves with rfl | rfl | rfl
  · change 71 ≤ 5 * (10 - (K ∩ H).card) + ∑ v ∈ K ∩ H, bareDegree G v at hRaw
    omega
  · change 81 ≤ 5 * (11 - (K ∩ H).card) + ∑ v ∈ K ∩ H, bareDegree G v at hRaw
    change 74 + (9 - ((I ∩ H) ∩ K).card) +
      (∑ v ∈ K ∩ H, (8 - bareContacts G (univ \ H) v)) +
      (∑ v ∈ (H \ (K ∩ H)).erase x, (2 - bareContacts G (K ∩ H) v)) ≤
        83 + (K ∩ H).card at hMarked
    have hWidth : (K ∩ H).card = 6 := by omega
    refine ⟨by omega, Or.inl ⟨rfl, hWidth, by omega, by omega, ?_, ?_⟩⟩
    · intro hZ
      omega
    · intro hOne hZ
      exact ⟨by omega, by omega, by omega, by omega⟩
  · change 90 ≤ 5 * (12 - (K ∩ H).card) + ∑ v ∈ K ∩ H, bareDegree G v at hRaw
    change 84 + (8 - ((I ∩ H) ∩ K).card) +
      (∑ v ∈ K ∩ H, (8 - bareContacts G (univ \ H) v)) +
      (∑ v ∈ (H \ (K ∩ H)).erase x, (2 - bareContacts G (K ∩ H) v)) ≤
        88 + (K ∩ H).card at hMarked
    have hWidth : (K ∩ H).card = 8 := by
      have hWidths : (K ∩ H).card = 6 ∨ (K ∩ H).card = 7 ∨ (K ∩ H).card = 8 := by omega
      rcases hWidths with hSix | hSeven | hEight
      · omega
      · omega
      · exact hEight
    refine ⟨by omega, Or.inr ⟨rfl, hWidth, by omega, by omega, by omega, ?_⟩⟩
    intro hZero
    exact ⟨by omega, by omega⟩

end Erdos151.Order67
