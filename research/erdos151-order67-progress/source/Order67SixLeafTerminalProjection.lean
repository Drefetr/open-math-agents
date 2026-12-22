import Order67HighRowProjection

/-! The leaf-side rank calculation for a six-leaf, fourteen-high terminal. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- The grade and marked budgets leave only an exact width-five XI or a
width-seven XII at an eight-spoke leaf among six such leaves. -/
private theorem six_leaf_terminal_rank_alternatives
    {m w p k : Nat} {F raw cost : Nat}
    (hm : m ≤ 3) (hWidth : w ≤ 1 + 2 * m)
    (hFloor : F = if m = 0 then 52 else if m = 1 then 63 else if m = 2 then 74 else 84)
    (hRaw : F + (9 - m - 2) ≤ 5 * (9 + m - w) + raw)
    (hGradeCap : raw + k ≤ 10 * w)
    (hMark : F + (9 - m - p) + cost ≤ 5 * (9 + m) + 28 + w)
    (hp : p ≤ 1) (hk : k ≤ 5)
    (hCostBase : w + 5 - 2 * k ≤ cost) :
    (m = 2 ∧ w = 5 ∧ k = 1 ∧ raw = 49 ∧ cost = 8) ∨
      (m = 3 ∧ w = 7 ∧ k ≥ 3) := by
  have hmCases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hmCases with hm0 | hm1 | hm2 | hm3
  · subst m
    simp [hFloor] at hRaw
    omega
  · subst m
    simp [hFloor] at hRaw
    omega
  · subst m
    simp [hFloor] at hRaw
    have hw : w = 5 := by omega
    subst w
    simp [hFloor] at hMark
    left
    exact ⟨rfl, rfl, by omega, by omega, by omega⟩
  · subst m
    simp [hFloor] at hRaw
    have hwLower : 6 ≤ w := by omega
    have hwUpper : w ≤ 7 := by omega
    have hwNotSix : w ≠ 6 := by
      intro hw
      subst w
      have hBase : 7 ≤ cost := by omega
      simp [hFloor] at hMark
      omega
    have hwSeven : w = 7 := by omega
    subst w
    simp [hFloor] at hMark
    right
    exact ⟨rfl, rfl, by omega⟩

/-- An extra deficit in an XI excludes that rank and leaves a width-seven
XII containing at least three peer leaves. -/
theorem six_leaf_terminal_rank_projection
    {m w p k : Nat} {F raw cost : Nat}
    (hm : m ≤ 3) (hWidth : w ≤ 1 + 2 * m)
    (hFloor : F = if m = 0 then 52 else if m = 1 then 63 else if m = 2 then 74 else 84)
    (hRaw : F + (9 - m - 2) ≤ 5 * (9 + m - w) + raw)
    (hGradeCap : raw + k ≤ 10 * w)
    (hMark : F + (9 - m - p) + cost ≤ 5 * (9 + m) + 28 + w)
    (hp : p ≤ 1) (hk : k ≤ 5)
    (hCostBase : w + 5 - 2 * k ≤ cost)
    (hCostTen : m = 2 → 1 ≤ cost - (w + 5 - 2 * k)) :
    m = 3 ∧ w = 7 ∧ k ≥ 3 := by
  rcases six_leaf_terminal_rank_alternatives hm hWidth hFloor hRaw hGradeCap hMark hp hk hCostBase with
    ⟨hm2, hw, hk1, _, hCost⟩ | hXII
  · have := hCostTen hm2
    omega
  · exact hXII

private theorem indicator_sum_eq_card_inter (S A : Finset (Fin n)) :
    (∑ z ∈ S, if z ∈ A then (1 : ℕ) else 0) = (S ∩ A).card := by
  classical
  rw [← sum_filter]
  have hFilter : S.filter (· ∈ A) = S ∩ A := by
    ext z
    simp
  simp [hFilter]

/-- The XI alternative at an eight-spoke leaf selects one peer and four
`(10,7)` highs. Every omitted peer has a selected high contact. -/
theorem six_leaf_terminal_alternatives_of_chain
    {I K H V W : Finset (Fin n)} {x : Fin n} {m : Nat}
    (hV : V.card = 6) (hH : H = V ∪ W)
    (hHcard : H.card = 14) (hxV : x ∈ V)
    (hIcard : I.card = 9) (hIlow : (I \ H).card = 8)
    (hOld : ∀ z ∈ I, Bare G x z)
    (hChain : OrdinaryEnlargementChain G I K m) (hInd : G.IsIndepSet K)
    (hMax : K.card ≤ 12)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hFloor : (K.card = 9 → 52 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 10 → 63 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 11 → 74 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 12 → 84 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2))
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hLeafGrade : ∀ z ∈ V, bareDegree G z = 9)
    (hLeafDegree : ∀ z ∈ V, bareContacts G H z = 1)
    (hNonmarkSpokes : ∀ z ∈ W, bareContacts G (univ \ H) z ≤ 7) :
    let S := K ∩ H
    (m = 2 ∧ S.card = 5 ∧ (S ∩ V).card = 1 ∧
      (∀ z ∈ S \ V, bareDegree G z = 10 ∧ bareContacts G (univ \ H) z = 7) ∧
      ∀ z ∈ (V \ S).erase x, bareContacts G S z = 1) ∨
    (m = 3 ∧ S.card = 7 ∧ (S ∩ V).card ≥ 3) := by
  classical
  let p := ((I ∩ H) ∩ K).card
  let w := (K ∩ H).card
  let k := (K ∩ H ∩ V).card
  let raw := ∑ z ∈ K ∩ H, bareDegree G z
  let cost := (∑ z ∈ K ∩ H, (8 - bareContacts G (univ \ H) z)) +
    (∑ z ∈ (H \ (K ∩ H)).erase x, (2 - bareContacts G (K ∩ H) z))
  have hx : x ∈ H := by rw [hH]; exact mem_union_left _ hxV
  have hKsize := (enlargement_chain_bounds hChain.toEnlargementChain).1
  have hm : m ≤ 3 := by omega
  have hKcard : K.card = 9 + m := by omega
  have hIhigh : (I ∩ H).card = 1 := by
    have hParts := card_inter_add_card_sdiff I H
    change (I ∩ H).card + (I \ H).card = I.card at hParts
    omega
  have hp : p ≤ 1 := by
    dsimp [p]
    exact (card_le_card inter_subset_left).trans (by omega)
  let F := if m = 0 then 52 else if m = 1 then 63 else if m = 2 then 74 else 84
  have hFloorF : F ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2 := by
    dsimp [F]
    obtain hm0 | hm1 | hm2 | hm3 := (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega)
    · subst m
      exact hFloor.1 (by omega)
    · subst m
      exact hFloor.2.1 (by omega)
    · subst m
      exact hFloor.2.2.1 (by omega)
    · subst m
      exact hFloor.2.2.2 (by omega)
  obtain ⟨_, hxOut, _, hSwidth, hRawBudget, hMarkBudget⟩ :=
    terminal_high_row_budgets hx hHcard (by omega) hOld hInd hChain hLow hSpokes hFloorF
  have hWidth : w ≤ 1 + 2 * m := by
    dsimp [w] at hSwidth ⊢
    omega
  have hRaw : F + (9 - m - 2) ≤ 5 * (9 + m - w) + raw := by
    have hKParts := card_inter_add_card_sdiff K H
    change (K ∩ H).card + (K \ H).card = K.card at hKParts
    change F + (I.card - m - 2) +
      (∑ z ∈ (H \ (K ∩ H)).erase x, (bareContacts G (K ∩ H) z - 2)) ≤
        5 * (K \ H).card + raw at hRawBudget
    dsimp [w, raw]
    rw [hKcard] at hKParts
    have hParts : w + (K \ H).card = 9 + m := by
      dsimp [w]
      omega
    rw [← hParts]
    omega
  have hMark : F + (9 - m - p) + cost ≤ 5 * (9 + m) + 28 + w := by
    have hMB := hMarkBudget
    change F + (I.card - m - p) +
      (∑ z ∈ K ∩ H, (8 - bareContacts G (univ \ H) z)) +
      (∑ z ∈ (H \ (K ∩ H)).erase x, (2 - bareContacts G (K ∩ H) z)) ≤
        5 * K.card + 28 + (K ∩ H).card at hMB
    rw [hIcard, hKcard] at hMB
    simpa [p, w, cost, Nat.add_assoc] using hMB
  have hFloorEq : F = if m = 0 then 52 else if m = 1 then 63 else if m = 2 then 74 else 84 := rfl
  let S := K ∩ H
  let peers := (V \ S).erase x
  let deficit := fun z => 8 - bareContacts G (univ \ H) z
  let shortage := fun z => 2 - bareContacts G S z
  have hS : S ⊆ H := inter_subset_right
  have hBase (z : Fin n) (hz : z ∈ S \ V) : 1 ≤ deficit z := by
    have hzH := hS (mem_sdiff.mp hz).1
    rw [hH] at hzH
    have hSpoke := hNonmarkSpokes z ((mem_union.mp hzH).resolve_left (mem_sdiff.mp hz).2)
    dsimp [deficit]
    omega
  have hzOut : x ∉ S := fun hz => hxOut (mem_inter.mp hz).1
  have hPeerParts := card_sdiff_add_card_inter V S
  rw [inter_comm V S] at hPeerParts
  have hPeerCard : peers.card + k = 5 := by
    have hErase := card_erase_of_mem (mem_sdiff.mpr ⟨hxV, hzOut⟩)
    change peers.card = (V \ S).card - 1 at hErase
    have hPositive : 0 < (V \ S).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hxV, hzOut⟩⟩
    change (V \ S).card + k = V.card at hPeerParts
    omega
  have hPeerSub : peers ⊆ (H \ S).erase x := by
    intro z hz
    obtain ⟨hne, hzD⟩ := mem_erase.mp hz
    obtain ⟨hzV, hzS⟩ := mem_sdiff.mp hzD
    exact mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨hH.symm ▸ mem_union_left W hzV, hzS⟩⟩
  have hPeerContact (z : Fin n) (hz : z ∈ peers) : bareContacts G S z ≤ 1 := by
    have hzV := (mem_sdiff.mp (mem_erase.mp hz).2).1
    have hContact : bareContacts G S z ≤ bareContacts G H z :=
      card_le_card (filter_subset_filter _ hS)
    exact hContact.trans (hLeafDegree z hzV).le
  have hPeerCost (P : Finset (Fin n)) (hP : P ⊆ peers) : P.card ≤ ∑ z ∈ P, shortage z := by
    calc
      _ = ∑ _z ∈ P, (1 : ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro z hz
        have := hPeerContact z (hP hz)
        dsimp [shortage]
        omega
  have hPeerSum := sum_le_sum_of_subset_of_nonneg (f := shortage) hPeerSub (fun _ _ _ => Nat.zero_le _)
  have hPeerShortage := (hPeerCost peers (fun _ hz => hz)).trans hPeerSum
  have hSelectedCost (P : Finset (Fin n)) (hP : P ⊆ S \ V) : P.card ≤ ∑ z ∈ P, deficit z := by
    calc
      _ = ∑ _z ∈ P, (1 : ℕ) := by simp
      _ ≤ _ := sum_le_sum fun z hz => hBase z (hP hz)
  have hSpokeSum := sum_le_sum_of_subset_of_nonneg (f := deficit)
    (sdiff_subset : S \ V ⊆ S) (fun _ _ _ => Nat.zero_le _)
  have hSpokeCost := (hSelectedCost (S \ V) (fun _ hz => hz)).trans hSpokeSum
  have hSelectedParts := card_inter_add_card_sdiff S V
  change k + (S \ V).card = w at hSelectedParts
  have hCostEq : cost = (∑ z ∈ S, deficit z) + (∑ z ∈ (H \ S).erase x, shortage z) := rfl
  have hCostBase : w + 5 - 2 * k ≤ cost := by omega
  have hGradeCap : raw + k ≤ 10 * w := by
    change (∑ z ∈ S, bareDegree G z) + (S ∩ V).card ≤ 10 * S.card
    rw [← indicator_sum_eq_card_inter, ← sum_add_distrib]
    calc
      _ ≤ ∑ _z ∈ S, (10 : ℕ) := by
        apply sum_le_sum
        intro z hz
        by_cases hzV : z ∈ V
        · simp [hzV, hLeafGrade z hzV]
        · simpa [hzV] using hHigh z (hS hz)
      _ = _ := by simp [Nat.mul_comm]
  rcases six_leaf_terminal_rank_alternatives hm hWidth hFloorEq hRaw hGradeCap hMark
    hp (by omega) hCostBase with ⟨hm2, hWidth5, hOne, hGrade49, hCost8⟩ | hXII
  · left
    have hFour : (S \ V).card = 4 := by omega
    have hFourPeers : peers.card = 4 := by omega
    rw [hCostEq] at hCost8
    have hDeficit4 : (∑ z ∈ S, deficit z) ≤ 4 := by omega
    have hShortage4 : (∑ z ∈ (H \ S).erase x, shortage z) ≤ 4 := by omega
    have hGradeSplit := sum_sdiff (f := bareDegree G) (show S ∩ V ⊆ S from inter_subset_left)
    rw [sdiff_inter_self_left] at hGradeSplit
    have hLeafSum : (∑ z ∈ S ∩ V, bareDegree G z) = 9 := by
      change (S ∩ V).card = 1 at hOne
      calc
        _ = ∑ _z ∈ S ∩ V, (9 : ℕ) := sum_congr rfl fun z hz => hLeafGrade z (mem_inter.mp hz).2
        _ = _ := by simp [hOne]
    change (∑ z ∈ S \ V, bareDegree G z) + (∑ z ∈ S ∩ V, bareDegree G z) = raw at hGradeSplit
    have hHigh40 : (∑ z ∈ S \ V, bareDegree G z) = 40 := by omega
    refine ⟨hm2, hWidth5, hOne, ?_, ?_⟩
    · intro z hz
      have hRestSize : ((S \ V).erase z).card = 3 := by rw [card_erase_of_mem hz, hFour]
      have hCeiling : (∑ y ∈ (S \ V).erase z, bareDegree G y) ≤ 30 := by
        calc
          _ ≤ ∑ _y ∈ (S \ V).erase z, (10 : ℕ) := sum_le_sum fun y hy =>
            hHigh y (hS (mem_sdiff.mp (mem_of_mem_erase hy)).1)
          _ = _ := by simp [hRestSize]
      have hSplitGrade := sum_erase_add (S \ V) (bareDegree G) hz
      have hzGrade := hHigh z (hS (mem_sdiff.mp hz).1)
      have hRest := hSelectedCost ((S \ V).erase z) (erase_subset _ _)
      rw [hRestSize] at hRest
      have hSplitDeficit := sum_erase_add (S \ V) deficit hz
      change _ + (8 - bareContacts G (univ \ H) z) = _ at hSplitDeficit
      have hDeficit := hSpokeSum.trans hDeficit4
      have hBaseOne := hBase z hz
      change 1 ≤ 8 - bareContacts G (univ \ H) z at hBaseOne
      exact ⟨by omega, by omega⟩
    · intro z hz
      have hRest := hPeerCost (peers.erase z) (erase_subset _ _)
      rw [card_erase_of_mem hz, hFourPeers] at hRest
      have hSplit := sum_erase_add peers shortage hz
      change _ + (2 - bareContacts G S z) = _ at hSplit
      have hContact := hPeerContact z hz
      have hShortage := hPeerSum.trans hShortage4
      change bareContacts G S z = 1
      omega
  · exact Or.inr hXII

/-- A leaf with eight low spokes must reach a width-seven XII with at
least three peer leaves when there are at most three `(10,7)` highs. -/
theorem six_leaf_terminal_projection_of_chain
    {I K H V W T : Finset (Fin n)} {x : Fin n} {m : Nat}
    (hV : V.card = 6) (hH : H = V ∪ W)
    (hHcard : H.card = 14) (hxV : x ∈ V)
    (hIcard : I.card = 9) (hIlow : (I \ H).card = 8)
    (hOld : ∀ z ∈ I, Bare G x z)
    (hChain : OrdinaryEnlargementChain G I K m) (hInd : G.IsIndepSet K)
    (hMax : K.card ≤ 12)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hFloor : (K.card = 9 → 52 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 10 → 63 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 11 → 74 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 12 → 84 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2))
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hLeafGrade : ∀ z ∈ V, bareDegree G z = 9)
    (hLeafDegree : ∀ z ∈ V, bareContacts G H z = 1)
    (hNonmarkSpokes : ∀ z ∈ W, bareContacts G (univ \ H) z ≤ 7)
    (hTenSeven : ∀ z ∈ W, bareDegree G z = 10 → bareContacts G (univ \ H) z = 7 → z ∈ T)
    (hT : T.card ≤ 3) :
    m = 3 ∧ (K ∩ H).card = 7 ∧ (K ∩ H ∩ V).card ≥ 3 := by
  rcases six_leaf_terminal_alternatives_of_chain hV hH hHcard hxV hIcard hIlow hOld
    hChain hInd hMax hLow hSpokes hFloor hHigh hLeafGrade hLeafDegree hNonmarkSpokes with
    ⟨_, hFive, hOne, hFourTen, _⟩ | hXII
  · have hParts := card_inter_add_card_sdiff (K ∩ H) V
    have hSub : (K ∩ H) \ V ⊆ T := by
      intro z hz
      have hzH := (mem_inter.mp (mem_sdiff.mp hz).1).2
      rw [hH] at hzH
      have hzW := (mem_union.mp hzH).resolve_left (mem_sdiff.mp hz).2
      exact hTenSeven z hzW (hFourTen z hz).1 (hFourTen z hz).2
    have hBound := (card_le_card hSub).trans hT
    omega
  · exact hXII

end Erdos151.Order67
