import Order67HighRowProjection
import Order67ResidualLeafCap

/-! Projecting an actual width-seven T terminal to its high row. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- The two-step width-seven terminal of a `(10,7)` high supplies the
rank and both budgets used in the six-leaf high projection. The two
enlargements lose at most two old contacts and two old low spokes. -/
theorem six_leaf_ten_seven_row_of_terminal {I K V W : Finset (Fin n)} {x : Fin n}
    (hV : V.card = 6) (hVW : Disjoint V W) (hH : (V ∪ W).card = 14) (hx : x ∈ W)
    (hOldSize : I.card = 10) (hOldLow : (I \ (V ∪ W)).card = 7)
    (hOld : ∀ z ∈ I, Bare G x z)
    (hChain : OrdinaryEnlargementChain G I K 2) (hInd : G.IsIndepSet K)
    (hWidth : (K ∩ (V ∪ W)).card = 7)
    (hHigh : ∀ z ∈ V ∪ W, bareDegree G z ≤ 10)
    (hLow : ∀ z ∉ V ∪ W, bareDegree G z ≤ 5)
    (hLeafGrade : ∀ z ∈ V, bareDegree G z = 9)
    (hLeafDegree : ∀ z ∈ V, bareContacts G (V ∪ W) z = 1)
    (hLeafSpokes : ∀ z ∈ V, bareContacts G (univ \ (V ∪ W)) z ≤ 8)
    (hNonmarkSpokes : ∀ z ∈ W, bareContacts G (univ \ (V ∪ W)) z ≤ 7)
    (hFloor : 84 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) :
    SixLeafTenSevenRow G V W (K ∩ (V ∪ W)) x := by
  classical
  let H := V ∪ W
  let S := K ∩ H
  let p := ((I ∩ H) ∩ K).card
  have hxH : x ∈ H := mem_union_right _ hx
  have hSH : S ⊆ H := inter_subset_right
  have hSK : S ⊆ K := inter_subset_left
  have hSSize : S.card = 7 := hWidth
  have hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8 := by
    intro z hz
    rcases mem_union.mp hz with hv | hw
    · exact hLeafSpokes z hv
    · exact (hNonmarkSpokes z hw).trans (by decide)
  obtain ⟨hSize, hxOut, _, _, hRawFloor, hMarkedFloor⟩ :=
    terminal_high_row_budgets hxH hH (by omega) hOld hInd hChain hLow hSpokes hFloor
  change 84 + (I.card - 2 - 2) + (∑ z ∈ (H \ S).erase x, (bareContacts G S z - 2)) ≤
    5 * (K \ H).card + (∑ z ∈ S, bareDegree G z) at hRawFloor
  have hGrade : (∑ z ∈ S, (bareDegree G z + (10 - bareDegree G z))) = 10 * S.card := by
    calc
      _ = ∑ _z ∈ S, (10 : ℕ) := by
        apply sum_congr rfl
        intro z hz
        have := hHigh z (hSH hz)
        omega
      _ = _ := by simp [Nat.mul_comm]
  rw [sum_add_distrib] at hGrade
  have hParts := card_inter_add_card_sdiff K H
  change S.card + (K \ H).card = K.card at hParts
  have hRaw : (∑ z ∈ S, (10 - bareDegree G z)) +
      (∑ z ∈ (H \ S).erase x, (bareContacts G S z - 2)) ≤ 5 := by omega
  have hOldParts := card_inter_add_card_sdiff I H
  change (I \ H).card = 7 at hOldLow
  have hp : p ≤ (I ∩ H).card := card_le_card inter_subset_left
  change 84 + (I.card - 2 - p) + (∑ z ∈ S, (8 - bareContacts G (univ \ H) z)) +
    (∑ z ∈ (H \ S).erase x, (2 - bareContacts G S z)) ≤
      5 * K.card + 28 + S.card at hMarkedFloor
  have hMarked : (∑ z ∈ S, (8 - bareContacts G (univ \ H) z)) +
      (∑ z ∈ (H \ S).erase x, (2 - bareContacts G S z)) ≤ 6 := by omega
  have hRank := six_leaf_ten_seven_rank_of_budgets hV hVW hx hSH hSSize
    hLeafGrade hLeafDegree hNonmarkSpokes hRaw hMarked
  exact ⟨hSH, fun _ hy _ hz => hInd (hSK hy) (hSK hz), fun h => hxOut (hSK h),
    hSSize, hRank, hRaw, hMarked⟩

/-- From the bare ten of a `(10,7)` center, the first ordinary local
terminal takes two steps and reaches width seven. Width six would spend
all of its raw slack on the center and require six grade-ten highs, which
cost at least six spoke deficits against an allowance of five. -/
theorem six_leaf_ten_seven_terminal_width {I K H : Finset (Fin n)} {x : Fin n} {m : ℕ}
    (hx : x ∈ H) (hH : H.card = 14) (hOldSize : I.card = 10)
    (hOldLow : (I \ H).card = 7) (hOld : ∀ z ∈ I, Bare G x z)
    (hChain : OrdinaryEnlargementChain G I K m) (hInd : G.IsIndepSet K)
    (hMax : K.card ≤ 12) (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hTen : ∀ z ∈ H, bareDegree G z = 10 → bareContacts G (univ \ H) z ≤ 7)
    (hFloor : (K.card = 10 → 63 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 11 → 74 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 12 → 84 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2)) :
    m = 2 ∧ (K ∩ H).card = 7 := by
  classical
  obtain ⟨hSize, hLost, _⟩ := enlargement_chain_bounds hChain.toEnlargementChain
  have hOldParts := card_inter_add_card_sdiff I H
  have hWidth := enlargement_chain_high_count (H := H) hChain.toEnlargementChain
  have hKeep := card_sdiff_add_card_inter I K
  have hContact : (I ∩ K).card ≤ bareContacts G K x := by
    apply card_le_card
    intro z hz
    obtain ⟨hzI, hzK⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨hzK, hOld z hzI⟩
  have hM : m ≤ 2 := by omega
  have hxOut : x ∉ K := by
    intro hxK
    have hPositive : 0 < (K.filter (Bare G x)).card := by
      change 0 < bareContacts G K x
      omega
    obtain ⟨z, hz⟩ := card_pos.mp hPositive
    obtain ⟨hzK, hxz⟩ := mem_filter.mp hz
    exact hInd hxK hzK hxz.1.ne hxz.1
  let gradeDeficit := ∑ z ∈ K ∩ H, (10 - bareDegree G z)
  let spokeDeficit := ∑ z ∈ K ∩ H, (8 - bareContacts G (univ \ H) z)
  have hRawCap : (∑ z ∈ K, bareDegree G z) + gradeDeficit ≤ 5 * K.card + 5 * (K ∩ H).card :=
    bare_degree_sum_add_high_deficit_le hHigh hLow
  have hTwo : m = 2 := by
    obtain ⟨hFloor10, hFloor11, _⟩ := hFloor
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with hm | hm | hm
    · have hRaw := terminal_floor_add_excess_le_bare_degree_sum hInd hx hxOut
        (hFloor10 (by omega))
      omega
    · have hRaw := terminal_floor_add_excess_le_bare_degree_sum hInd hx hxOut
        (hFloor11 (by omega))
      omega
    · exact hm
  refine ⟨hTwo, ?_⟩
  have hFloor12 := hFloor.2.2 (by omega)
  have hRaw := terminal_floor_add_excess_le_bare_degree_sum hInd hx hxOut hFloor12
  by_contra hNotSeven
  have hSix : (K ∩ H).card = 6 := by omega
  have hCost : 6 ≤ gradeDeficit + spokeDeficit := by
    dsimp [gradeDeficit, spokeDeficit]
    rw [← sum_add_distrib]
    calc
      _ = ∑ _z ∈ K ∩ H, (1 : ℕ) := by simp [hSix]
      _ ≤ _ := by
        apply sum_le_sum
        intro z hz
        have hzH := (mem_inter.mp hz).2
        by_cases h : bareDegree G z = 10
        · have := hTen z hzH h
          omega
        · have := hHigh z hzH
          omega
  have hOldLowLost : ((I \ H) \ K).card ≤ m :=
    (card_le_card (sdiff_subset_sdiff_left K sdiff_subset)).trans hLost
  have hLowKeep := card_sdiff_add_card_inter (I \ H) K
  have hContactLow : ((I \ H) ∩ K).card ≤ bareContacts G (K \ H) x := by
    apply card_le_card
    intro z hz
    obtain ⟨hzOld, hzK⟩ := mem_inter.mp hz
    obtain ⟨hzI, hzH⟩ := mem_sdiff.mp hzOld
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzK, hzH⟩, hOld z hzI⟩
  have hMarked := bare_selected_spoke_deficit_and_center_low_bound hInd hH hx hxOut hLow hSpokes hFloor12
  change 84 + bareContacts G (K \ H) x + spokeDeficit ≤ _ at hMarked
  omega

open Classical in
/-- Every `(10,7)` vertex in the six-leaf setting has an ordinary local
terminal whose high support satisfies the projected row constraints. -/
theorem exists_six_leaf_ten_seven_row {V W : Finset (Fin n)} {x : Fin n}
    (hV : V.card = 6) (hVW : Disjoint V W) (hH : (V ∪ W).card = 14) (hx : x ∈ W)
    (hDegree : bareDegree G x = 10) (hSpokeCount : bareContacts G (univ \ (V ∪ W)) x = 7)
    (hHigh : ∀ z ∈ V ∪ W, bareDegree G z ≤ 10)
    (hLow : ∀ z ∉ V ∪ W, bareDegree G z ≤ 5)
    (hLeafGrade : ∀ z ∈ V, bareDegree G z = 9)
    (hLeafDegree : ∀ z ∈ V, bareContacts G (V ∪ W) z = 1)
    (hLeafSpokes : ∀ z ∈ V, bareContacts G (univ \ (V ∪ W)) z ≤ 8)
    (hNonmarkSpokes : ∀ z ∈ W, bareContacts G (univ \ (V ∪ W)) z ≤ 7)
    (hMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hFloor : ∀ K : Finset (Fin n), G.IsIndepSet K → OrdinaryLocal G K →
      (K.card = 10 → 63 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 11 → 74 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 12 → 84 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2)) :
    ∃ K : Finset (Fin n), OrdinaryEnlargementChain G (univ.filter (Bare G x)) K 2 ∧
      G.IsIndepSet K ∧ OrdinaryLocal G K ∧ SixLeafTenSevenRow G V W (K ∩ (V ∪ W)) x := by
  classical
  let H := V ∪ W
  let I := univ.filter (Bare G x)
  have hI : I.card = 10 := hDegree
  have hOld : ∀ z ∈ I, Bare G x z := fun _ hz => (mem_filter.mp hz).2
  have hILow : (I \ H).card = 7 := by
    have hEq : I \ H = (univ \ H).filter (Bare G x) := by
      ext z
      simp [I, and_comm]
    rw [hEq]
    exact hSpokeCount
  have hInd : G.IsIndepSet I := by
    intro a ha b hb _ hab
    exact (hOld a ha).2 ⟨b, (hOld b hb).1.symm, hab.symm⟩
  obtain ⟨K, m, hK, hLocal, hChain⟩ := exists_ordinary_local_after_adjacency_enlargements hInd
  have hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8 := by
    intro z hz
    rcases mem_union.mp hz with hv | hw
    · exact hLeafSpokes z hv
    · exact (hNonmarkSpokes z hw).trans (by decide)
  have hTen : ∀ z ∈ H, bareDegree G z = 10 → bareContacts G (univ \ H) z ≤ 7 := by
    intro z hz hzTen
    rcases mem_union.mp hz with hv | hw
    · have := hLeafGrade z hv
      omega
    · exact hNonmarkSpokes z hw
  obtain ⟨hm, hWidth⟩ := six_leaf_ten_seven_terminal_width (mem_union_right _ hx) hH hI hILow hOld
    hChain hK (hMax K hK) hHigh hLow hSpokes hTen (hFloor K hK hLocal)
  subst m
  have hSize := (enlargement_chain_bounds hChain.toEnlargementChain).1
  have hFloor12 := (hFloor K hK hLocal).2.2 (by omega)
  exact ⟨K, hChain, hK, hLocal, six_leaf_ten_seven_row_of_terminal hV hVW hH hx hI hILow hOld hChain hK hWidth
    hHigh hLow hLeafGrade hLeafDegree hLeafSpokes hNonmarkSpokes hFloor12⟩

end Erdos151.Order67
