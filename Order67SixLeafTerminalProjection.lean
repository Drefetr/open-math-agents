import Order67HighRowProjection

/-! The leaf-side rank calculation for a six-leaf, fourteen-high terminal. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- A convenient arithmetic form of the six-leaf terminal projection.
The hypotheses are exactly the two inequalities supplied by
`terminal_high_row_budgets`, together with the grade and mark costs on the
chosen high set.  This isolates the leaf-side rank argument from the
graph-specific derivation of those costs. -/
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
    have hkSmall : k ≤ 1 := by omega
    have hCostContr : 9 ≤ cost := by
      have := hCostTen rfl
      omega
    simp [hFloor] at hMark
    omega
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
    omega

private theorem indicator_sum_eq_card_inter (S A : Finset (Fin n)) :
    (∑ z ∈ S, if z ∈ A then (1 : ℕ) else 0) = (S ∩ A).card := by
  classical
  rw [← sum_filter]
  have hFilter : S.filter (· ∈ A) = S ∩ A := by
    ext z
    simp
  simp [hFilter]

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
  have hPeerShortage : peers.card ≤ ∑ z ∈ (H \ S).erase x, shortage z := by
    calc
      _ = ∑ _z ∈ peers, (1 : ℕ) := by simp
      _ ≤ ∑ z ∈ peers, shortage z := by
        apply sum_le_sum
        intro z hz
        have hzV := (mem_sdiff.mp (mem_erase.mp hz).2).1
        have hContact : bareContacts G S z ≤ bareContacts G H z :=
          card_le_card (filter_subset_filter _ hS)
        have := hLeafDegree z hzV
        dsimp [shortage]
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hPeerSub (fun _ _ _ => Nat.zero_le _)
  have hSelectedCost (P : Finset (Fin n)) (hP : P ⊆ S \ V) : P.card ≤ ∑ z ∈ P, deficit z := by
    calc
      _ = ∑ _z ∈ P, (1 : ℕ) := by simp
      _ ≤ _ := sum_le_sum fun z hz => hBase z (hP hz)
  have hSpokeCost := (hSelectedCost (S \ V) (fun _ hz => hz)).trans
    (sum_le_sum_of_subset_of_nonneg (f := deficit) (sdiff_subset : S \ V ⊆ S) (fun _ _ _ => Nat.zero_le _))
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
  have hCostExtra : m = 2 → 1 ≤ cost - (w + 5 - 2 * k) := by
    intro hm2
    have hRaw11 := hRaw
    simp [F, hm2] at hRaw11
    have hW5 : w = 5 := by omega
    have hRaw49 : 49 ≤ raw := by omega
    obtain ⟨z, hz, hzTen, hzNotT⟩ : ∃ z ∈ S, bareDegree G z = 10 ∧ z ∉ T := by
      by_contra! hNone
      have hCap : raw ≤ 9 * w + T.card := by
        change (∑ z ∈ S, bareDegree G z) ≤ 9 * S.card + T.card
        calc
          _ ≤ ∑ z ∈ S, (9 + if z ∈ T then (1 : ℕ) else 0) := by
            apply sum_le_sum
            intro z hz
            have hGrade := hHigh z (hS hz)
            by_cases hIn : z ∈ T
            · simpa [hIn] using hGrade
            · have hNotTen : bareDegree G z ≠ 10 := fun h => hIn (hNone z hz h)
              simp only [if_neg hIn, Nat.add_zero]
              omega
          _ = 9 * S.card + (S ∩ T).card := by
            rw [sum_add_distrib, indicator_sum_eq_card_inter]
            simp [Nat.mul_comm]
          _ ≤ _ := Nat.add_le_add_left (card_le_card inter_subset_right) _
      omega
    have hzV : z ∉ V := fun h => by have := hLeafGrade z h; omega
    have hzW : z ∈ W := by
      have hzH := hS hz
      rw [hH] at hzH
      exact (mem_union.mp hzH).resolve_left hzV
    have hSpoke6 : bareContacts G (univ \ H) z ≤ 6 := by
      have hSeven := hNonmarkSpokes z hzW
      have hNotSeven : bareContacts G (univ \ H) z ≠ 7 := fun h => hzNotT (hTenSeven z hzW hzTen h)
      omega
    have hExtra : 2 ≤ deficit z := by dsimp [deficit]; omega
    have hzNonmark : z ∈ S \ V := mem_sdiff.mpr ⟨hz, hzV⟩
    have hRest := hSelectedCost ((S \ V).erase z) ((erase_subset _ _).trans (fun _ hz => hz))
    rw [card_erase_of_mem hzNonmark] at hRest
    have hTotal := sum_erase_add (S \ V) deficit hzNonmark
    have hAll := sum_le_sum_of_subset_of_nonneg (f := deficit) (sdiff_subset : S \ V ⊆ S)
      (fun _ _ _ => Nat.zero_le _)
    have hPositive : 0 < (S \ V).card := card_pos.mpr ⟨z, hzNonmark⟩
    omega
  have hrank := six_leaf_terminal_rank_projection hm hWidth hFloorEq hRaw hGradeCap hMark
    hp (by omega) hCostBase hCostExtra
  exact ⟨hrank.1, by simpa [w] using hrank.2.1, by simpa [k] using hrank.2.2⟩

end Erdos151.Order67
