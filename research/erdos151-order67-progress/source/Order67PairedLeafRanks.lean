import Order67HighRowProjection

/-! Exact centered terminal ranks at two paired eight-spoke highs. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- The effective degree floor at a terminal of order nine plus `m`. -/
def pairedLeafFloor (m : Nat) : Nat :=
  if m = 0 then 52 else if m = 1 then 63 else if m = 2 then 74 else 84

private theorem paired_leaf_rank_arithmetic
    {m p w g t d s e : Nat}
    (hm : m ≤ 3) (hp : p ≤ 1) (hWidth : w ≤ p + 2 * m)
    (hSize : w ≤ 9 + m) (hTen : t ≤ w - p)
    (hGrade : g ≤ 9 * w + t) (hDeficit : w - p + t ≤ d)
    (hRaw : pairedLeafFloor m + (9 - m - 2) + e ≤ 5 * (9 + m - w) + g)
    (hMarked : pairedLeafFloor m + (9 - m - p) + d + s ≤ 5 * (9 + m) + 28 + w) :
    p = 1 ∧ e = 0 ∧ s = 0 ∧
      ((m = 2 ∧ w = 5 ∧ g = 49 ∧ t = 4 ∧ d = 8) ∨
       (m = 3 ∧ w = 7 ∧ g = 63 ∧ t = 0 ∧ d = 6)) := by
  have hCases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hCases with rfl | rfl | rfl | rfl
  · simp [pairedLeafFloor] at hRaw
    omega
  · simp [pairedLeafFloor] at hRaw
    omega
  · simp [pairedLeafFloor] at hRaw hMarked
    have hw : w = 5 := by omega
    omega
  · simp [pairedLeafFloor] at hRaw hMarked
    have hw : 6 ≤ w := by omega
    have hpEq : p = 1 := by omega
    have hwEq : w = 7 := by omega
    omega

private theorem term_eq_of_sum_eq {α : Type*} {S : Finset α} {f g : α → Nat}
    (hLe : ∀ x ∈ S, f x ≤ g x) (hSum : (∑ x ∈ S, f x) = ∑ x ∈ S, g x)
    (x : α) (hx : x ∈ S) : f x = g x := by
  by_contra hNe
  have hLt := lt_of_le_of_ne (hLe x hx) hNe
  have hSumLt := sum_lt_sum hLe ⟨x, hx, hLt⟩
  omega

/-- Each terminal from a paired mark keeps its mate. It uses either four
six-spoke grade tens at order eleven or six seven-spoke grade nines at
order twelve. Every other omitted high receives exactly two high contacts,
and there is no low excess. -/
theorem paired_leaf_terminal_ranks
    {n : Nat} {G : SimpleGraph (Fin n)} {I K H : Finset (Fin n)}
    {x y : Fin n} {m : Nat}
    (hH : H.card = 14) (hx : x ∈ H) (hy : y ∈ H)
    (hI : I.card = 9) (hPeer : I ∩ H = {y})
    (hOld : ∀ z ∈ I, Bare G x z)
    (hChain : OrdinaryEnlargementChain G I K m)
    (hInd : G.IsIndepSet K) (hMax : K.card ≤ 12)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hPeerGrade : bareDegree G y = 9)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hNonmark : ∀ z ∈ H \ {x, y}, bareContacts G (univ \ H) z ≤ 7)
    (hNoTenSeven : ∀ z ∈ H \ {x, y}, bareDegree G z = 10 →
      bareContacts G (univ \ H) z ≤ 6)
    (hFloor : pairedLeafFloor m ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) :
    let S := K ∩ H
    let P := S \ {y}
    y ∈ K ∧ (∀ z ∈ (H \ S).erase x, bareContacts G S z = 2) ∧
      (∑ z ∈ (univ \ H) \ K, (bareContacts G K z - 2)) = 0 ∧
      ((m = 2 ∧ P.card = 4 ∧
          ∀ z ∈ P, bareDegree G z = 10 ∧ bareContacts G (univ \ H) z = 6) ∨
       (m = 3 ∧ P.card = 6 ∧
          ∀ z ∈ P, bareDegree G z = 9 ∧ bareContacts G (univ \ H) z = 7)) := by
  classical
  let S := K ∩ H
  let P := S \ {y}
  let Q := P.filter fun z => bareDegree G z = 10
  let U := (H \ S).erase x
  let deficit z := 8 - bareContacts G (univ \ H) z
  let shortage z := 2 - bareContacts G S z
  let excess z := bareContacts G S z - 2
  let w := S.card
  let p := ((I ∩ H) ∩ K).card
  let g := ∑ z ∈ S, bareDegree G z
  let d := ∑ z ∈ S, deficit z
  let s := ∑ z ∈ U, shortage z
  let e := ∑ z ∈ U, excess z
  have hChainSize := (enlargement_chain_bounds hChain.toEnlargementChain).1
  rw [hI] at hChainSize
  have hm : m ≤ 3 := by omega
  obtain ⟨hSize, hxOut, _, hWidth, hRaw, hMarked⟩ :=
    terminal_high_row_budgets hx hH (by omega) hOld hInd hChain hLow hSpokes hFloor
  have hParts := card_inter_add_card_sdiff K H
  change w + (K \ H).card = K.card at hParts
  have hLowCount : (K \ H).card = 9 + m - w := by omega
  have hwSize : w ≤ 9 + m := by omega
  have hYEq : S ∩ {y} = (I ∩ H) ∩ K := by
    rw [hPeer]
    ext z
    simp only [S, mem_inter, mem_singleton]
    constructor
    · exact fun h => ⟨h.2, h.1.1⟩
    · rintro ⟨rfl, hyK⟩
      exact ⟨⟨hyK, hy⟩, rfl⟩
  have hPParts := card_inter_add_card_sdiff S {y}
  rw [hYEq] at hPParts
  change p + P.card = w at hPParts
  have hp : p ≤ 1 := by
    change ((I ∩ H) ∩ K).card ≤ 1
    rw [hPeer]
    simpa using card_le_card (show {y} ∩ K ⊆ {y} from inter_subset_left)
  have hPSub : P ⊆ S := sdiff_subset
  have hQSub : Q ⊆ P := filter_subset _ _
  have hQCard : Q.card ≤ w - p := by have := card_le_card hQSub; omega
  have hNonmarkMem (z : Fin n) (hz : z ∈ P) : z ∈ H \ {x, y} := by
    have hzS := (mem_sdiff.mp hz).1
    have hzKH := mem_inter.mp hzS
    simp only [mem_sdiff, mem_insert, mem_singleton]
    exact ⟨hzKH.2, fun h => h.elim (fun heq => hxOut (heq ▸ hzKH.1))
      (fun heq => (mem_sdiff.mp hz).2 (mem_singleton.mpr heq))⟩
  have hCountIndicator :
      (∑ z ∈ P, if bareDegree G z = 10 then (1 : Nat) else 0) = Q.card := by
    rw [← sum_filter]
    simp [Q]
  have hGradeBound : g ≤ 9 * w + Q.card := by
    have hPeerSplit := sum_sdiff (f := bareDegree G)
      (show S ∩ {y} ⊆ S from inter_subset_left)
    rw [sdiff_inter_self_left] at hPeerSplit
    have hPeerBound : (∑ z ∈ S ∩ {y}, bareDegree G z) ≤ 9 * p := by
      calc
        _ ≤ ∑ _z ∈ S ∩ {y}, (9 : Nat) := by
          apply sum_le_sum
          intro z hz
          have heq := mem_singleton.mp (mem_inter.mp hz).2
          simp [heq, hPeerGrade]
        _ = _ := by rw [hYEq]; simp [p, Nat.mul_comm]
    have hPBound :
        (∑ z ∈ P, bareDegree G z) ≤ 9 * P.card + Q.card := by
      calc
        _ ≤ ∑ z ∈ P, (9 + if bareDegree G z = 10 then (1 : Nat) else 0) := by
          apply sum_le_sum
          intro z hz
          have h := hHigh z (mem_sdiff.mp (hNonmarkMem z hz)).1
          split <;> omega
        _ = _ := by rw [sum_add_distrib, hCountIndicator]; simp [Nat.mul_comm]
    change (∑ z ∈ P, bareDegree G z) + _ = g at hPeerSplit
    omega
  have hDefBound : w - p + Q.card ≤ d := by
    calc
      _ = ∑ z ∈ P, (1 + if bareDegree G z = 10 then (1 : Nat) else 0) := by
        rw [sum_add_distrib, hCountIndicator]
        simp
        omega
      _ ≤ ∑ z ∈ P, deficit z := by
        apply sum_le_sum
        intro z hz
        have h := hNonmark z (hNonmarkMem z hz)
        dsimp [deficit]
        split
        · have := hNoTenSeven z (hNonmarkMem z hz) ‹bareDegree G z = 10›
          omega
        · omega
      _ ≤ d := sum_le_sum_of_subset_of_nonneg hPSub (fun _ _ _ => Nat.zero_le _)
  change w ≤ p + 2 * m at hWidth
  change pairedLeafFloor m + (I.card - m - 2) + e ≤ 5 * (K \ H).card + g at hRaw
  rw [hI, hLowCount] at hRaw
  change pairedLeafFloor m + (I.card - m - p) + d + s ≤ 5 * K.card + 28 + w at hMarked
  rw [hI, hChainSize] at hMarked
  obtain ⟨hpEq, heZero, hsZero, hRanks⟩ :=
    paired_leaf_rank_arithmetic hm hp hWidth hwSize hQCard hGradeBound hDefBound hRaw hMarked
  have hyK : y ∈ K := by
    change ((I ∩ H) ∩ K).card = 1 at hpEq
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < ((I ∩ H) ∩ K).card by omega)
    have hzY : z = y := by
      have hzI := (mem_inter.mp hz).1
      rw [hPeer] at hzI
      exact mem_singleton.mp hzI
    simpa [hzY] using (mem_inter.mp hz).2
  refine ⟨hyK, ?_, ?_, ?_⟩
  · intro z hz
    have he := single_le_sum (f := excess) (fun _ _ => Nat.zero_le _) hz
    have hs := single_le_sum (f := shortage) (fun _ _ => Nat.zero_le _) hz
    change excess z ≤ e at he
    change shortage z ≤ s at hs
    rw [heZero] at he
    rw [hsZero] at hs
    change bareContacts G S z - 2 ≤ 0 at he
    change 2 - bareContacts G S z ≤ 0 at hs
    exact le_antisymm (Nat.sub_eq_zero_iff_le.mp (le_antisymm he (Nat.zero_le _)))
      (Nat.sub_eq_zero_iff_le.mp (le_antisymm hs (Nat.zero_le _)))
  · have hOldLost := (enlargement_chain_bounds hChain.toEnlargementChain).2.1
    have hOldPart := card_sdiff_add_card_inter I K
    have hOldContacts : (I ∩ K).card ≤ bareContacts G K x := by
      apply card_le_card
      intro z hz
      exact mem_filter.mpr ⟨(mem_inter.mp hz).2, hOld z (mem_inter.mp hz).1⟩
    have hBudget := terminal_floor_add_excess_le_bare_degree_sum hInd hx hxOut hFloor
    have hSumSplit := sum_sdiff (f := bareDegree G) (show S ⊆ K from inter_subset_left)
    change (∑ z ∈ K \ (K ∩ H), bareDegree G z) + g = _ at hSumSplit
    rw [sdiff_inter_self_left] at hSumSplit
    have hLowGrade : (∑ z ∈ K \ H, bareDegree G z) ≤ 5 * (9 + m - w) := by
      rw [← hLowCount]
      simpa [Nat.mul_comm] using
        (sum_le_sum (fun z hz => hLow z (mem_sdiff.mp hz).2) :
          (∑ z ∈ K \ H, bareDegree G z) ≤ ∑ _z ∈ K \ H, (5 : Nat))
    rcases hRanks with ⟨hmEq, hwEq, hgEq, _, _⟩ | ⟨hmEq, hwEq, hgEq, _, _⟩ <;>
      rw [hmEq, hwEq] at hLowGrade <;> rw [hmEq] at hBudget hOldLost <;>
      simp [pairedLeafFloor] at hBudget <;> omega
  · have hDefSum : (∑ z ∈ P, deficit z) ≤ d :=
      sum_le_sum_of_subset_of_nonneg hPSub (fun _ _ _ => Nat.zero_le _)
    rcases hRanks with ⟨hmEq, hwEq, hgEq, hQEq, hdEq⟩ | ⟨hmEq, hwEq, hgEq, hQEq, hdEq⟩
    · left
      have hPCard : P.card = 4 := by omega
      have hQP : Q = P := eq_of_subset_of_card_le hQSub (by omega)
      have hAllTen (z : Fin n) (hz : z ∈ P) : bareDegree G z = 10 := by
        have hzQ : z ∈ Q := by rwa [hQP]
        exact (mem_filter.mp hzQ).2
      have hDefTwo (z : Fin n) (hz : z ∈ P) : 2 ≤ deficit z := by
        have := hNoTenSeven z (hNonmarkMem z hz) (hAllTen z hz)
        dsimp [deficit]
        omega
      have hDefConst : (∑ _z ∈ P, (2 : Nat)) = 8 := by simp [hPCard]
      have hDefLower := sum_le_sum hDefTwo
      refine ⟨hmEq, hPCard, fun z hz => ⟨hAllTen z hz, ?_⟩⟩
      have hEq := term_eq_of_sum_eq hDefTwo (by omega) z hz
      dsimp [deficit] at hEq
      omega
    · right
      have hPCard : P.card = 6 := by omega
      have hQEmpty : Q = ∅ := card_eq_zero.mp hQEq
      have hGradeLe (z : Fin n) (hz : z ∈ S) : bareDegree G z ≤ 9 := by
        by_cases hzy : z = y
        · simp [hzy, hPeerGrade]
        · have h := hHigh z (mem_inter.mp hz).2
          by_contra hNot
          have hzQ : z ∈ Q := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hz, by simpa using hzy⟩, by omega⟩
          simp [hQEmpty] at hzQ
      have hGradeConst : (∑ _z ∈ S, (9 : Nat)) = 63 := by simp [show S.card = 7 from hwEq]
      have hDefOne (z : Fin n) (hz : z ∈ P) : 1 ≤ deficit z := by
        have := hNonmark z (hNonmarkMem z hz)
        dsimp [deficit]
        omega
      have hDefConst : (∑ _z ∈ P, (1 : Nat)) = 6 := by simp [hPCard]
      have hDefLower := sum_le_sum hDefOne
      refine ⟨hmEq, hPCard, fun z hz => ⟨?_, ?_⟩⟩
      · exact term_eq_of_sum_eq hGradeLe (by omega) z (hPSub hz)
      · have hEq := term_eq_of_sum_eq hDefOne (by omega) z hz
        dsimp [deficit] at hEq
        omega

end Erdos151.Order67
