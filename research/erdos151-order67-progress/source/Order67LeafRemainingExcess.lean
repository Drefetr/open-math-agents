import Order67BarePacking

/-! Saturation of the marked budget at a six-leaf XII choosing three peers. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

open Classical in
/-- A width-seven XII with three peer leaves spends its entire marked
budget. The four other choices have seven spokes, every omitted peer is
covered, and the omitted nonmarks have at least two high contacts. -/
theorem six_leaf_three_peer_terminal_exact {H V K : Finset (Fin n)} {x : Fin n}
    (hH : H.card = 14) (hV : V.card = 6) (hVH : V ⊆ H)
    (hx : x ∈ V) (hxOut : x ∉ K) (hInd : G.IsIndepSet K)
    (hSize : K.card = 12) (hWidth : (K ∩ H).card = 7)
    (hThree : (K ∩ H ∩ V).card = 3)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hNonmark : ∀ z ∈ H \ V, bareContacts G (univ \ H) z ≤ 7)
    (hLeafDegree : ∀ z ∈ V, bareContacts G H z = 1)
    (hKeep : 5 ≤ (bareRetainedLows G H K x).card)
    (hFloor : 84 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) :
    let S := K ∩ H
    (∀ z ∈ S \ V, bareContacts G (univ \ H) z = 7) ∧
    (∀ z ∈ (V \ S).erase x, bareContacts G S z = 1) ∧
    (∀ z ∈ H \ (V ∪ S), 2 ≤ bareContacts G S z) ∧
    bareRemainingExcess G H K x = 0 := by
  let S := K ∩ H
  let P := S \ V
  let U := (V \ S).erase x
  let O := (H \ K).erase x
  let deficit z := 8 - bareContacts G (univ \ H) z
  let shortage z := 2 - bareContacts G S z
  have hP : P.card = 4 := by
    have h := card_inter_add_card_sdiff S V
    change (S ∩ V).card = 3 at hThree
    change S.card = 7 at hWidth
    change (S ∩ V).card + P.card = S.card at h
    omega
  have hU : U.card = 2 := by
    have h := card_sdiff_add_card_inter V S
    rw [inter_comm V S] at h
    change (S ∩ V).card = 3 at hThree
    have hxV : x ∈ V \ S := mem_sdiff.mpr ⟨hx, fun h => hxOut (mem_inter.mp h).1⟩
    have hErase := card_erase_add_one hxV
    change U.card + 1 = (V \ S).card at hErase
    omega
  have hSub : U ⊆ O := by
    intro z hz
    obtain ⟨hne, hzVU⟩ := mem_erase.mp hz
    obtain ⟨hzV, hzS⟩ := mem_sdiff.mp hzVU
    exact mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨hVH hzV, fun hzK => hzS (mem_inter.mpr ⟨hzK, hVH hzV⟩)⟩⟩
  have hDeficit (z : Fin n) (hz : z ∈ P) : 1 ≤ deficit z := by
    have hW := hNonmark z (mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hz).1).2, (mem_sdiff.mp hz).2⟩)
    dsimp [deficit]
    omega
  have hContact (z : Fin n) (hz : z ∈ U) : bareContacts G S z ≤ 1 := by
    have hzV := (mem_sdiff.mp (mem_of_mem_erase hz)).1
    have hMono : bareContacts G S z ≤ bareContacts G H z :=
      card_le_card (filter_subset_filter _ (show S ⊆ H from inter_subset_right))
    exact hMono.trans (hLeafDegree z hzV).le
  have hShortage (z : Fin n) (hz : z ∈ U) : 1 ≤ shortage z := by
    have := hContact z hz
    dsimp [shortage]
    omega
  have hCost (Y : Finset (Fin n)) (f : Fin n → ℕ) (hF : ∀ z ∈ Y, 1 ≤ f z) :
      Y.card ≤ ∑ z ∈ Y, f z := by
    calc
      _ = ∑ _z ∈ Y, (1 : ℕ) := by simp
      _ ≤ _ := sum_le_sum hF
  have hDS := sum_le_sum_of_subset_of_nonneg (f := deficit) (show P ⊆ S from sdiff_subset)
    (fun _ _ _ => Nat.zero_le _)
  have hSO := sum_le_sum_of_subset_of_nonneg (f := shortage) hSub (fun _ _ _ => Nat.zero_le _)
  have hD := hCost P deficit hDeficit
  have hUCost := hCost U shortage hShortage
  have hCap := bare_terminal_remaining_excess_cap hInd (hVH hx) hxOut
    (fun z hz => hLow z (mem_sdiff.mp hz).2)
    (fun z hz => hSpokes z (mem_inter.mp hz).2) hFloor
  change 84 + (bareRetainedLows G H K x).card + (∑ z ∈ S, deficit z) + (∑ z ∈ O, shortage z) +
    bareRemainingExcess G H K x ≤ 5 * K.card + (K ∩ H).card + 2 * H.card at hCap
  have hDExact : (∑ z ∈ P, deficit z) = 4 := by omega
  have hOExact : (∑ z ∈ O, shortage z) = 2 := by omega
  have hUExact : (∑ z ∈ U, shortage z) = 2 := by omega
  refine ⟨?_, ?_, ?_, by omega⟩
  · intro z hz
    have hRest := hCost (P.erase z) deficit fun y hy => hDeficit y (mem_of_mem_erase hy)
    rw [card_erase_of_mem hz, hP] at hRest
    have hSum := sum_erase_add P deficit hz
    have hOne := hDeficit z hz
    dsimp [deficit] at hSum hOne hRest hDExact
    omega
  · intro z hz
    have hRest := hCost (U.erase z) shortage fun y hy => hShortage y (mem_of_mem_erase hy)
    rw [card_erase_of_mem hz, hU] at hRest
    have hSum := sum_erase_add U shortage hz
    have hAtMost := hContact z hz
    dsimp [shortage] at hSum hRest hUExact
    change bareContacts G S z = 1
    omega
  · intro z hz
    obtain ⟨hzH, hzOut⟩ := mem_sdiff.mp hz
    have hzV : z ∉ V := fun h => hzOut (mem_union_left _ h)
    have hzS : z ∉ S := fun h => hzOut (mem_union_right _ h)
    have hzO : z ∈ O := mem_erase.mpr ⟨fun h => hzV (h.symm ▸ hx),
      mem_sdiff.mpr ⟨hzH, fun h => hzS (mem_inter.mpr ⟨h, hzH⟩)⟩⟩
    have hzU : z ∉ U := fun h => hzV (mem_sdiff.mp (mem_of_mem_erase h)).1
    have hInsert := sum_le_sum_of_subset_of_nonneg (f := shortage)
      (insert_subset_iff.mpr ⟨hzO, hSub⟩) (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert hzU] at hInsert
    dsimp [shortage] at hInsert hUExact hOExact
    change 2 ≤ bareContacts G S z
    omega

end Erdos151.Order67
