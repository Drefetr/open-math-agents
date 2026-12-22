import Order67SixLeafTerminalProjection
import Order67SixLeafTRowProjection
import Order67GraphTerminalOverlap
import Order67ThreeTLeafRows

/-! Ambient labelled-row overlap for the three-T high graph. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- Pull an ambient row back to the fourteen high labels. -/
noncomputable def labelledThreeTRow {n : Nat} (e : Fin 14 ↪ Fin n)
    (R : Finset (Fin n)) : Finset (Fin 14) := by
  classical
  exact univ.filter fun j => e j ∈ R

@[simp] theorem mem_labelledThreeTRow {n : Nat} (e : Fin 14 ↪ Fin n)
    (R : Finset (Fin n)) (j : Fin 14) : j ∈ labelledThreeTRow e R ↔ e j ∈ R := by
  classical
  simp [labelledThreeTRow]

open Classical in
/-- Label intersections count precisely the ambient high intersection. -/
theorem labelled_three_t_row_inter_card {n : Nat} (e : Fin 14 ↪ Fin n)
    (K R : Finset (Fin n)) :
    (labelledThreeTRow e K ∩ labelledThreeTRow e R).card =
      ((K ∩ R) ∩ univ.map e).card := by
  have hImage : (labelledThreeTRow e K ∩ labelledThreeTRow e R).image e =
      (K ∩ R) ∩ univ.map e := by
    ext x
    simp only [mem_image, mem_inter, labelledThreeTRow, mem_filter, mem_univ, true_and,
      mem_map]
    constructor
    · rintro ⟨j, ⟨hjK, hjR⟩, rfl⟩
      exact ⟨⟨hjK, hjR⟩, j, rfl⟩
    · rintro ⟨⟨hxK, hxR⟩, j, rfl⟩
      exact ⟨j, ⟨hxK, hxR⟩, rfl⟩
  rw [← hImage, card_image_of_injective _ e.injective]

open Classical in
/-- A raw-exact T receiver bounds shared high labels by the source's swap
count. Label 9 is exempted from low-goodness because the source row omits it. -/
theorem three_t_labelled_exact_directed_overlap {n : Nat} {G : SimpleGraph (Fin n)}
    (e : Fin 14 ↪ Fin n) {I K R : Finset (Fin n)} {m : Nat}
    {source receiver : Fin n}
    (hChain : OrdinaryEnlargementChain G I K m)
    (hGain : (K ∩ univ.map e).card = (I ∩ univ.map e).card + 2 * m)
    (hOld : ∀ l ∈ I, Bare G source l)
    (hInd : G.IsIndepSet R) (hSourceIn : source ∈ R) (hSourceOut : source ∉ K)
    (hNineOut : e 9 ∉ K)
    (hGood : ∀ x ∈ univ.map e, x ≠ e 9 → ∀ l ∉ univ.map e, G.Adj x l → Bare G x l)
    (hReceiverHigh : receiver ∈ univ.map e) (hReceiverOut : receiver ∉ R)
    (hFloor : 84 ≤ ∑ x ∈ univ \ R, min (bareContacts G R x) 2)
    (hRaw : (∑ x ∈ R, bareDegree G x) ≤ 90)
    (hCenter : 8 ≤ bareContacts G R receiver) :
    (labelledThreeTRow e K ∩ labelledThreeTRow e R).card ≤ m := by
  let H := univ.map e
  let shared := (K ∩ R) ∩ H
  have hGoodShared : ∀ x ∈ shared, ∀ l ∉ H, G.Adj x l → Bare G x l := by
    intro x hx
    have hxK := (mem_inter.mp (mem_inter.mp hx).1).1
    have hxH := (mem_inter.mp hx).2
    have hxNe : x ≠ e 9 := fun h => hNineOut (h ▸ hxK)
    exact hGood x hxH hxNe
  have hh := ordinary_terminal_directed_raw_bound (shared := shared)
    (floor := 84) (gradeCost := 0) (rawCap := 90) hChain hGain hOld hInd hSourceIn
    hSourceOut (fun _ hx => (mem_inter.mp (mem_inter.mp hx).1).1)
    (fun _ hx => (mem_inter.mp (mem_inter.mp hx).1).2) hGoodShared
    hReceiverHigh hReceiverOut hFloor (by simpa using hRaw)
  rw [labelled_three_t_row_inter_card]
  change shared.card ≤ m
  omega

open Classical in
/-- Ambient projection for the fixed three-T high graph. Both the source
and the single T7 receiver are actual saturated ordinary chains. The source
retains old mate 10. Its bare edge to label 9 excludes label 9 from the source
row. Rank and packing fields remain explicit
inputs from the ambient order-67 reduction. -/
theorem three_t_ambient_source_receiver_contradiction
    {n : Nat} {G : SimpleGraph (Fin n)}
    (e : Fin 14 ↪ Fin n) (I K I7 R7 : Finset (Fin n))
    (hEdges : ∀ i j, ThreeTHighAdjacent i j ↔ Bare G (e i) (e j))
    (hChain : OrdinaryEnlargementChain G I K 3)
    (hGain : (K ∩ univ.map e).card = (I ∩ univ.map e).card + 2 * 3)
    (hOld : ∀ l ∈ I, Bare G (e 3) l)
    (hKInd : G.IsIndepSet K) (hOldMate : e 10 ∈ I)
    (hWidth : (labelledThreeTRow e K).card = 7)
    (hLeaves : 3 ≤ (labelledThreeTRow e K ∩ threeTLeafMarks).card)
    (hGood : ∀ x ∈ univ.map e, x ≠ e 9 → ∀ l ∉ univ.map e, G.Adj x l → Bare G x l)
    (hChain7 : OrdinaryEnlargementChain G I7 R7 2)
    (hGain7 : (R7 ∩ univ.map e).card = (I7 ∩ univ.map e).card + 2 * 2)
    (hOld7 : ∀ z, Bare G (e 7) z → z ∈ I7)
    (hInd7 : G.IsIndepSet R7) (hOut7 : e 7 ∉ R7)
    (hFloor7 : 84 ≤ ∑ x ∈ univ \ R7, min (bareContacts G R7 x) 2)
    (hRaw7 : (∑ x ∈ R7, bareDegree G x) ≤ 90)
    (hCenter7 : 8 ≤ bareContacts G R7 (e 7))
    (hSize7 : (labelledThreeTRow e R7).card = 7)
    (hLeaves7 : (labelledThreeTRow e R7 ∩ threeTLeafMarks).card = 5) : False := by
  let H := univ.map e
  have hHigh (j : Fin 14) : e j ∈ H := mem_map.mpr ⟨j, mem_univ _, rfl⟩
  have hTenIn : e 10 ∈ K :=
    (enlargement_chain_of_full_high_gain hChain.toEnlargementChain hGain).1
      (mem_inter.mpr ⟨hOldMate, hHigh 10⟩)
  have hThreeOut : e 3 ∉ K := by
    intro hh
    have hBare := (hEdges 3 10).mp (by decide)
    exact hKInd hh hTenIn hBare.1.ne hBare.1
  have hNineOut : e 9 ∉ K := by
    intro hh
    have hBare := (hEdges 9 10).mp (by decide)
    exact hKInd hh hTenIn hBare.1.ne hBare.1
  have hInd (R : Finset (Fin n)) (hR : G.IsIndepSet R) :
      ThreeTHighIndependent (labelledThreeTRow e R) := by
    intro i hi j hj hij
    have hBare := (hEdges i j).mp hij
    exact hR ((mem_labelledThreeTRow e R i).mp hi) ((mem_labelledThreeTRow e R j).mp hj)
      hBare.1.ne hBare.1
  have hKeep7 : ∀ j, ThreeTHighAdjacent 7 j → j ∈ labelledThreeTRow e R7 := by
    have hKeep := (enlargement_chain_of_full_high_gain hChain7.toEnlargementChain hGain7).1
    intro j hj
    apply (mem_labelledThreeTRow e R7 j).mpr
    exact hKeep (mem_inter.mpr ⟨hOld7 (e j) ((hEdges 7 j).mp hj), hHigh j⟩)
  have hRow7 : labelledThreeTRow e R7 = threeTSeventhSupport :=
    three_t_seventh_high_row_eq _ (hInd R7 hInd7) hKeep7 hSize7 hLeaves7
  have hSourceIn : e 3 ∈ R7 := by
    apply (mem_labelledThreeTRow e R7 3).mp
    rw [hRow7]
    decide
  have hOverlap : (labelledThreeTRow e K ∩ threeTSeventhSupport).card ≤ 3 := by
    rw [← hRow7]
    exact three_t_labelled_exact_directed_overlap e hChain hGain hOld hInd7 hSourceIn
      hThreeOut hNineOut hGood (hHigh 7) hOut7 hFloor7 hRaw7 hCenter7
  exact three_t_leaf_high_row_contradiction _ (hInd K hKInd)
    ((mem_labelledThreeTRow e K 3).not.mpr hThreeOut)
    ((mem_labelledThreeTRow e K 10).mpr hTenIn) hWidth hLeaves hOverlap

/-- Two selected six-spoke nonmarks rule out the four-leaf option. -/
theorem three_t_two_six_spoke_force_five {n : Nat} {G : SimpleGraph (Fin n)}
    {V W S : Finset (Fin n)} {x a b : Fin n}
    (hV : V.card = 6) (hVW : Disjoint V W) (hx : x ∈ W)
    (hRow : SixLeafTenSevenRow G V W S x)
    (ha : a ∈ S ∩ W) (hb : b ∈ S ∩ W) (hab : a ≠ b)
    (ha6 : bareContacts G (univ \ (V ∪ W)) a ≤ 6)
    (hb6 : bareContacts G (univ \ (V ∪ W)) b ≤ 6)
    (hLeaf : ∀ v ∈ V, bareContacts G (V ∪ W) v = 1)
    (hNonmark : ∀ v ∈ W, bareContacts G (univ \ (V ∪ W)) v ≤ 7) :
    (S ∩ V).card = 5 := by
  classical
  rcases hRow.leaf_rank with hFour | hFive
  · exfalso
    let B := S \ V
    let cost := fun v => 8 - bareContacts G (univ \ (V ∪ W)) v
    have haB : a ∈ B := mem_sdiff.mpr ⟨(mem_inter.mp ha).1, fun h => (disjoint_left.mp hVW) h (mem_inter.mp ha).2⟩
    have hbB : b ∈ B := mem_sdiff.mpr ⟨(mem_inter.mp hb).1, fun h => (disjoint_left.mp hVW) h (mem_inter.mp hb).2⟩
    have hbErase : b ∈ B.erase a := mem_erase.mpr ⟨hab.symm, hbB⟩
    have hCount := card_inter_add_card_sdiff S V
    have hB : B.card = 3 := by change (S ∩ V).card + B.card = S.card at hCount; have := hRow.width; omega
    have hRest : ((B.erase a).erase b).card = 1 := by rw [card_erase_of_mem hbErase, card_erase_of_mem haB, hB]
    have hRestCost : 1 ≤ ∑ z ∈ (B.erase a).erase b, cost z := by
      calc
        _ = ∑ _z ∈ (B.erase a).erase b, (1 : Nat) := by simp [hRest]
        _ ≤ _ := by
          apply sum_le_sum
          intro z hz
          have hzB := mem_of_mem_erase (mem_of_mem_erase hz)
          obtain ⟨hzS, hzV⟩ := mem_sdiff.mp hzB
          have hzW := (mem_union.mp (hRow.subset hzS)).resolve_left hzV
          have := hNonmark z hzW
          change 1 ≤ 8 - bareContacts G (univ \ (V ∪ W)) z
          omega
    have hSplitA := sum_erase_add B cost haB
    have hSplitB := sum_erase_add (B.erase a) cost hbErase
    have hDeficit := sum_le_sum_of_subset_of_nonneg (f := cost)
      (show B ⊆ S from sdiff_subset) (fun _ _ _ => Nat.zero_le _)
    have hLeafCount := card_inter_add_card_sdiff V S
    rw [inter_comm, hFour, hV] at hLeafCount
    have hOmitted : V \ S ⊆ ((V ∪ W) \ S).erase x := by
      intro v hv
      obtain ⟨hvV, hvS⟩ := mem_sdiff.mp hv
      exact mem_erase.mpr ⟨fun he => (disjoint_left.mp hVW) hvV (he.symm ▸ hx), mem_sdiff.mpr ⟨mem_union_left _ hvV, hvS⟩⟩
    have hLeafShortage : (V \ S).card ≤ ∑ v ∈ V \ S, (2 - bareContacts G S v) := by
      calc
        _ = ∑ _v ∈ V \ S, (1 : Nat) := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro v hv
          have hOne : bareContacts G S v ≤ 1 := by
            calc
              _ ≤ bareContacts G (V ∪ W) v := card_le_card (filter_subset_filter (Bare G v) hRow.subset)
              _ = 1 := hLeaf v (mem_sdiff.mp hv).1
          omega
    have hShortage := sum_le_sum_of_subset_of_nonneg (f := fun v => 2 - bareContacts G S v)
      hOmitted (fun _ _ _ => Nat.zero_le _)
    have hMarked := hRow.marked
    change (∑ z ∈ S, cost z) + (∑ z ∈ ((V ∪ W) \ S).erase x, (2 - bareContacts G S z)) ≤ 6 at hMarked
    have haCost : 2 ≤ cost a := by dsimp [cost]; omega
    have hbCost : 2 ≤ cost b := by dsimp [cost]; omega
    omega
  · exact hFive

/-- Five grade-nine leaves force the receiver's raw degree sum below 91. -/
theorem three_t_five_leaf_raw_cap {n : Nat} {G : SimpleGraph (Fin n)}
    {H V K : Finset (Fin n)} (hVH : V ⊆ H)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hLeaf : ∀ z ∈ V, bareDegree G z = 9)
    (hSize : K.card = 12) (hWidth : (K ∩ H).card = 7)
    (hFive : (K ∩ V).card = 5) :
    (∑ z ∈ K, bareDegree G z) ≤ 90 := by
  have hDeficit : 5 ≤ ∑ z ∈ K ∩ H, (10 - bareDegree G z) := by
    calc
      _ = ∑ _z ∈ K ∩ V, (1 : Nat) := by simp [hFive]
      _ = ∑ z ∈ K ∩ V, (10 - bareDegree G z) := by
        apply sum_congr rfl
        intro z hz
        rw [hLeaf z (mem_inter.mp hz).2]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (show K ∩ V ⊆ K ∩ H from fun _ hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hVH (mem_inter.mp hz).2⟩)
        (fun _ _ _ => Nat.zero_le _)
  have hCap := bare_degree_sum_add_high_deficit_le (S := K) hHigh hLow
  omega

open Classical in
/-- The receiver's ambient terminal has the exact rank and raw cap needed
for the directed-overlap argument. -/
theorem three_t_receiver_from_ambient {n : Nat} {G : SimpleGraph (Fin n)}
    {V W : Finset (Fin n)} {x a b : Fin n}
    (hV : V.card = 6) (hVW : Disjoint V W) (hH : (V ∪ W).card = 14) (hx : x ∈ W)
    (hDegree : bareDegree G x = 10) (hSpokeCount : bareContacts G (univ \ (V ∪ W)) x = 7)
    (hHigh : ∀ z ∈ V ∪ W, bareDegree G z ≤ 10)
    (hLow : ∀ z ∉ V ∪ W, bareDegree G z ≤ 5)
    (hLeafGrade : ∀ z ∈ V, bareDegree G z = 9)
    (hLeafDegree : ∀ z ∈ V, bareContacts G (V ∪ W) z = 1)
    (hLeafSpokes : ∀ z ∈ V, bareContacts G (univ \ (V ∪ W)) z ≤ 8)
    (hNonmarkSpokes : ∀ z ∈ W, bareContacts G (univ \ (V ∪ W)) z ≤ 7)
    (haW : a ∈ W) (hbW : b ∈ W) (hab : a ≠ b)
    (hax : Bare G x a) (hbx : Bare G x b)
    (ha6 : bareContacts G (univ \ (V ∪ W)) a ≤ 6)
    (hb6 : bareContacts G (univ \ (V ∪ W)) b ≤ 6)
    (hMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hFloor : ∀ K : Finset (Fin n), G.IsIndepSet K → OrdinaryLocal G K →
      (K.card = 10 → 63 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 11 → 74 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 12 → 84 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2)) :
    ∃ K : Finset (Fin n),
      OrdinaryEnlargementChain G (univ.filter (Bare G x)) K 2 ∧
      G.IsIndepSet K ∧ OrdinaryLocal G K ∧
      (K ∩ (V ∪ W)).card = 7 ∧ (K ∩ V).card = 5 ∧
      (∑ z ∈ K, bareDegree G z) ≤ 90 ∧ 8 ≤ bareContacts G K x := by
  classical
  let H := V ∪ W
  let I := univ.filter (Bare G x)
  obtain ⟨K, hChain, hInd, hLocal, hRow⟩ :=
    exists_six_leaf_ten_seven_row hV hVW hH hx hDegree hSpokeCount hHigh hLow
      hLeafGrade hLeafDegree hLeafSpokes hNonmarkSpokes hMax hFloor
  have hI : I.card = 10 := hDegree
  have hILow : (I \ H).card = 7 := by
    have hEq : I \ H = (univ \ H).filter (Bare G x) := by
      ext z
      simp [I, and_comm]
    rw [hEq]
    exact hSpokeCount
  have hParts := card_inter_add_card_sdiff I H
  have hWidth : (K ∩ H).card = 7 := hRow.width
  have hGain : (K ∩ H).card = (I ∩ H).card + 2 * 2 := by omega
  have hKeep := (enlargement_chain_of_full_high_gain hChain.toEnlargementChain hGain).1
  have haK : a ∈ K := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hax⟩, mem_union_right _ haW⟩)
  have hbK : b ∈ K := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hbx⟩, mem_union_right _ hbW⟩)
  have haRow : a ∈ (K ∩ H) ∩ W := mem_inter.mpr ⟨mem_inter.mpr ⟨haK, mem_union_right _ haW⟩, haW⟩
  have hbRow : b ∈ (K ∩ H) ∩ W := mem_inter.mpr ⟨mem_inter.mpr ⟨hbK, mem_union_right _ hbW⟩, hbW⟩
  have hFiveRow := three_t_two_six_spoke_force_five hV hVW hx hRow haRow hbRow hab ha6 hb6 hLeafDegree hNonmarkSpokes
  have hInter : (K ∩ H) ∩ V = K ∩ V := by
    ext z
    simp only [mem_inter]
    constructor
    · rintro ⟨⟨hzK, _⟩, hzV⟩
      exact ⟨hzK, hzV⟩
    · rintro ⟨hzK, hzV⟩
      exact ⟨⟨hzK, mem_union_left _ hzV⟩, hzV⟩
  have hFive : (K ∩ V).card = 5 := by rw [hInter] at hFiveRow; exact hFiveRow
  have hSize := (enlargement_chain_bounds hChain.toEnlargementChain).1
  change K.card = I.card + 2 at hSize
  have hKSize : K.card = 12 := by omega
  have hRaw := three_t_five_leaf_raw_cap (show V ⊆ H from subset_union_left) hHigh hLow hLeafGrade hKSize hWidth hFive
  have hLost := (enlargement_chain_bounds hChain.toEnlargementChain).2.1
  change (I \ K).card ≤ 2 at hLost
  have hKeepCard := card_sdiff_add_card_inter I K
  have hContact : (I ∩ K).card ≤ bareContacts G K x := by
    apply card_le_card
    intro z hz
    exact mem_filter.mpr ⟨(mem_inter.mp hz).2, (mem_filter.mp (mem_inter.mp hz).1).2⟩
  refine ⟨K, hChain, hInd, hLocal, hWidth, hFive, hRaw, ?_⟩
  omega

open Classical in
/-- Pulling a row and a labelled mark set back through an embedding
preserves the size of their intersection. -/
theorem labelled_three_t_marks_card {n : Nat} (e : Fin 14 ↪ Fin n)
    (R : Finset (Fin n)) (M : Finset (Fin 14)) :
    (labelledThreeTRow e R ∩ M).card = (R ∩ M.map e).card := by
  have hImage : (labelledThreeTRow e R ∩ M).map e = R ∩ M.map e := by
    ext x
    simp only [mem_map, mem_inter, mem_labelledThreeTRow]
    constructor
    · rintro ⟨j, ⟨hjR, hjM⟩, rfl⟩
      exact ⟨hjR, j, hjM, rfl⟩
    · rintro ⟨hxR, j, hjM, rfl⟩
      exact ⟨j, ⟨hxR, hjM⟩, rfl⟩
  rw [← hImage, card_map]

open Classical in
/-- Combine an ambient receiver with the fixed labelled source geometry. -/
theorem three_t_contradiction_from_constructed_receiver
    {n : Nat} {G : SimpleGraph (Fin n)}
    (e : Fin 14 ↪ Fin n) (I K R : Finset (Fin n))
    (hEdges : ∀ i j, ThreeTHighAdjacent i j ↔ Bare G (e i) (e j))
    (hChain : OrdinaryEnlargementChain G I K 3)
    (hGain : (K ∩ univ.map e).card = (I ∩ univ.map e).card + 2 * 3)
    (hOld : ∀ l ∈ I, Bare G (e 3) l)
    (hKInd : G.IsIndepSet K) (hOldMate : e 10 ∈ I)
    (hWidth : (labelledThreeTRow e K).card = 7)
    (hLeaves : 3 ≤ (labelledThreeTRow e K ∩ threeTLeafMarks).card)
    (hGood : ∀ x ∈ univ.map e, x ≠ e 9 → ∀ l ∉ univ.map e, G.Adj x l → Bare G x l)
    (hChain7 : OrdinaryEnlargementChain G (univ.filter (Bare G (e 7))) R 2)
    (hInd7 : G.IsIndepSet R)
    (hSize7 : (R ∩ univ.map e).card = 7)
    (hLeaves7 : (R ∩ threeTLeafMarks.map e).card = 5)
    (hFloor7 : 84 ≤ ∑ x ∈ univ \ R, min (bareContacts G R x) 2)
    (hRaw7 : (∑ x ∈ R, bareDegree G x) ≤ 90)
    (hCenter7 : 8 ≤ bareContacts G R (e 7))
    (hDegree7 : bareDegree G (e 7) = 10)
    (hSpokes7 : bareContacts G (univ \ univ.map e) (e 7) = 7) : False := by
  let H := univ.map e
  let I7 := univ.filter (Bare G (e 7))
  have hI : I7.card = 10 := hDegree7
  have hLow : (I7 \ H).card = 7 := by
    have hEq : I7 \ H = (univ \ H).filter (Bare G (e 7)) := by
      ext z
      simp [I7, and_comm]
    rw [hEq]
    exact hSpokes7
  have hParts := card_inter_add_card_sdiff I7 H
  change (R ∩ H).card = 7 at hSize7
  have hGain7 : (R ∩ H).card = (I7 ∩ H).card + 2 * 2 := by omega
  have hOut7 : e 7 ∉ R := by
    intro h
    have hPositive : 0 < (R.filter (Bare G (e 7))).card := by
      change 0 < bareContacts G R (e 7)
      omega
    obtain ⟨z, hz⟩ := card_pos.mp hPositive
    have ⟨hzR, hzB⟩ := mem_filter.mp hz
    exact hInd7 h hzR hzB.1.ne hzB.1
  have hLabelSize : (labelledThreeTRow e R).card = 7 := by
    have h := labelled_three_t_marks_card e R univ
    simpa [labelledThreeTRow] using h.trans hSize7
  have hLabelLeaves : (labelledThreeTRow e R ∩ threeTLeafMarks).card = 5 := by
    rw [labelled_three_t_marks_card]
    exact hLeaves7
  apply three_t_ambient_source_receiver_contradiction e I K I7 R hEdges hChain hGain hOld hKInd
    hOldMate hWidth hLeaves hGood hChain7 hGain7
    (fun z hz => mem_filter.mpr ⟨mem_univ _, hz⟩) hInd7 hOut7 hFloor7 hRaw7 hCenter7
    hLabelSize hLabelLeaves

open Classical in
/-- Fixed three-T geometry excludes the given source chain, constructing
the T7 receiver from the ambient degree, spoke and terminal bounds. -/
theorem three_t_contradiction_from_ambient_receiver
    {n : Nat} {G : SimpleGraph (Fin n)}
    (e : Fin 14 ↪ Fin n) (I K V W : Finset (Fin n))
    (hEdges : ∀ i j, ThreeTHighAdjacent i j ↔ Bare G (e i) (e j))
    (hChain : OrdinaryEnlargementChain G I K 3)
    (hGain : (K ∩ univ.map e).card = (I ∩ univ.map e).card + 2 * 3)
    (hOld : ∀ l ∈ I, Bare G (e 3) l)
    (hKInd : G.IsIndepSet K) (hOldMate : e 10 ∈ I)
    (hWidth : (labelledThreeTRow e K).card = 7)
    (hLeaves : 3 ≤ (labelledThreeTRow e K ∩ threeTLeafMarks).card)
    (hGood : ∀ x ∈ univ.map e, x ≠ e 9 → ∀ l ∉ univ.map e, G.Adj x l → Bare G x l)
    (hVLabels : V = threeTLeafMarks.map e) (hHLabels : V ∪ W = univ.map e)
    (hV : V.card = 6) (hVW : Disjoint V W) (hH : (V ∪ W).card = 14)
    (hx : e 7 ∈ W) (ha : e 11 ∈ W) (hb : e 13 ∈ W)
    (hDegree : bareDegree G (e 7) = 10)
    (hSpokes : bareContacts G (univ \ (V ∪ W)) (e 7) = 7)
    (hHigh : ∀ z ∈ V ∪ W, bareDegree G z ≤ 10)
    (hLow : ∀ z ∉ V ∪ W, bareDegree G z ≤ 5)
    (hLeafGrade : ∀ z ∈ V, bareDegree G z = 9)
    (hLeafDegree : ∀ z ∈ V, bareContacts G (V ∪ W) z = 1)
    (hLeafSpokes : ∀ z ∈ V, bareContacts G (univ \ (V ∪ W)) z ≤ 8)
    (hNonmarkSpokes : ∀ z ∈ W, bareContacts G (univ \ (V ∪ W)) z ≤ 7)
    (ha6 : bareContacts G (univ \ (V ∪ W)) (e 11) ≤ 6)
    (hb6 : bareContacts G (univ \ (V ∪ W)) (e 13) ≤ 6)
    (hMax : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 12)
    (hFloor : ∀ S : Finset (Fin n), G.IsIndepSet S → OrdinaryLocal G S →
      (S.card = 10 → 63 ≤ ∑ z ∈ univ \ S, min (bareContacts G S z) 2) ∧
      (S.card = 11 → 74 ≤ ∑ z ∈ univ \ S, min (bareContacts G S z) 2) ∧
      (S.card = 12 → 84 ≤ ∑ z ∈ univ \ S, min (bareContacts G S z) 2)) : False := by
  have hab : e 11 ≠ e 13 := fun hh => by have := e.injective hh; contradiction
  have hax : Bare G (e 7) (e 11) := (hEdges 7 11).mp (by decide)
  have hbx : Bare G (e 7) (e 13) := (hEdges 7 13).mp (by decide)
  obtain ⟨R, hChain7, hInd7, hLocal7, hWidth7, hLeaves7, hRaw7, hCenter7⟩ :=
    three_t_receiver_from_ambient hV hVW hH hx hDegree hSpokes hHigh hLow hLeafGrade
      hLeafDegree hLeafSpokes hNonmarkSpokes ha hb hab hax hbx ha6 hb6 hMax hFloor
  have hSize := (enlargement_chain_bounds hChain7.toEnlargementChain).1
  have hI : (univ.filter (Bare G (e 7))).card = 10 := hDegree
  have hRSize : R.card = 12 := by omega
  have hFloor7 := (hFloor R hInd7 hLocal7).2.2 hRSize
  apply three_t_contradiction_from_constructed_receiver e I K R hEdges hChain hGain hOld
    hKInd hOldMate hWidth hLeaves hGood hChain7 hInd7
    (by simpa [hHLabels] using hWidth7) (by simpa [hVLabels] using hLeaves7)
    hFloor7 hRaw7 hCenter7 hDegree
  simpa [hHLabels] using hSpokes

open Classical in
/-- Transfer the source chain's width and leaf count to fourteen labels. -/
theorem three_t_labelled_source_projection
    {n : Nat}
    (e : Fin 14 ↪ Fin n) (I K V : Finset (Fin n))
    (hV : V = threeTLeafMarks.map e)
    (hI : I.card = 9) (hILow : (I \ univ.map e).card = 8)
    (hWidth : (K ∩ univ.map e).card = 7)
    (hLeaves : 3 ≤ (K ∩ univ.map e ∩ V).card) :
    (K ∩ univ.map e).card = (I ∩ univ.map e).card + 2 * 3 ∧
    (labelledThreeTRow e K).card = 7 ∧
    3 ≤ (labelledThreeTRow e K ∩ threeTLeafMarks).card := by
  have hParts := card_inter_add_card_sdiff I (univ.map e)
  have hGain : (K ∩ univ.map e).card = (I ∩ univ.map e).card + 2 * 3 := by omega
  have hLabelWidth : (labelledThreeTRow e K).card = 7 := by
    have h := labelled_three_t_marks_card e K univ
    simpa [labelledThreeTRow] using h.trans hWidth
  have hVH : V ⊆ univ.map e := by
    rw [hV]
    intro z hz
    obtain ⟨j, _, rfl⟩ := mem_map.mp hz
    exact mem_map.mpr ⟨j, mem_univ _, rfl⟩
  have hInter : K ∩ univ.map e ∩ V = K ∩ V := by
    ext z
    simp only [mem_inter]
    constructor
    · rintro ⟨⟨hzK, _⟩, hzV⟩
      exact ⟨hzK, hzV⟩
    · rintro ⟨hzK, hzV⟩
      exact ⟨⟨hzK, hVH hzV⟩, hzV⟩
  have hLabelLeaves : 3 ≤ (labelledThreeTRow e K ∩ threeTLeafMarks).card := by
    rw [labelled_three_t_marks_card, ← hV, ← hInter]
    exact hLeaves
  exact ⟨hGain, hLabelWidth, hLabelLeaves⟩

open Classical in
/-- The fixed three-T geometry contradicts the ambient terminal bounds.
Both the source and receiver are constructed from their bare neighborhoods. -/
theorem three_t_contradiction_from_bare_neighborhoods
    {n : Nat} {G : SimpleGraph (Fin n)}
    (e : Fin 14 ↪ Fin n) (V W T : Finset (Fin n))
    (hEdges : ∀ i j, ThreeTHighAdjacent i j ↔ Bare G (e i) (e j))
    (hGood : ∀ x ∈ univ.map e, x ≠ e 9 → ∀ l ∉ univ.map e, G.Adj x l → Bare G x l)
    (hVLabels : V = threeTLeafMarks.map e) (hHLabels : V ∪ W = univ.map e)
    (hV : V.card = 6) (hVW : Disjoint V W) (hH : (V ∪ W).card = 14)
    (hSourceV : e 3 ∈ V) (hx : e 7 ∈ W) (ha : e 11 ∈ W) (hb : e 13 ∈ W)
    (hSourceSpokes : bareContacts G (univ \ (V ∪ W)) (e 3) = 8)
    (hDegree : bareDegree G (e 7) = 10)
    (hSpokes : bareContacts G (univ \ (V ∪ W)) (e 7) = 7)
    (hHigh : ∀ z ∈ V ∪ W, bareDegree G z ≤ 10)
    (hLow : ∀ z ∉ V ∪ W, bareDegree G z ≤ 5)
    (hLeafGrade : ∀ z ∈ V, bareDegree G z = 9)
    (hLeafDegree : ∀ z ∈ V, bareContacts G (V ∪ W) z = 1)
    (hLeafSpokes : ∀ z ∈ V, bareContacts G (univ \ (V ∪ W)) z ≤ 8)
    (hNonmarkSpokes : ∀ z ∈ W, bareContacts G (univ \ (V ∪ W)) z ≤ 7)
    (hTenSeven : ∀ z ∈ W, bareDegree G z = 10 →
      bareContacts G (univ \ (V ∪ W)) z = 7 → z ∈ T)
    (hT : T.card ≤ 3)
    (ha6 : bareContacts G (univ \ (V ∪ W)) (e 11) ≤ 6)
    (hb6 : bareContacts G (univ \ (V ∪ W)) (e 13) ≤ 6)
    (hMax : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 12)
    (hFloor : ∀ S : Finset (Fin n), G.IsIndepSet S → OrdinaryLocal G S →
      (S.card = 9 → 52 ≤ ∑ z ∈ univ \ S, min (bareContacts G S z) 2) ∧
      (S.card = 10 → 63 ≤ ∑ z ∈ univ \ S, min (bareContacts G S z) 2) ∧
      (S.card = 11 → 74 ≤ ∑ z ∈ univ \ S, min (bareContacts G S z) 2) ∧
      (S.card = 12 → 84 ≤ ∑ z ∈ univ \ S, min (bareContacts G S z) 2)) : False := by
  let H := V ∪ W
  let I := univ.filter (Bare G (e 3))
  have hI : I.card = 9 := hLeafGrade (e 3) hSourceV
  have hOld : ∀ z ∈ I, Bare G (e 3) z := fun _ hz => (mem_filter.mp hz).2
  have hILow : (I \ H).card = 8 := by
    have hEq : I \ H = (univ \ H).filter (Bare G (e 3)) := by
      ext z
      simp [I, and_comm]
    rw [hEq]
    exact hSourceSpokes
  have hInd : G.IsIndepSet I := by
    intro a ha b hb _ hab
    exact (hOld a ha).2 ⟨b, (hOld b hb).1.symm, hab.symm⟩
  obtain ⟨K, m, hKInd, hLocal, hChain⟩ :=
    exists_ordinary_local_after_adjacency_enlargements hInd
  have hAllSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8 := by
    intro z hz
    rcases mem_union.mp hz with hv | hw
    · exact hLeafSpokes z hv
    · exact (hNonmarkSpokes z hw).trans (by decide)
  obtain ⟨hm, hWidth, hLeaves⟩ := six_leaf_terminal_projection_of_chain
    hV rfl hH hSourceV hI hILow hOld hChain hKInd (hMax K hKInd)
    hLow hAllSpokes (hFloor K hKInd hLocal) hHigh hLeafGrade hLeafDegree
    hNonmarkSpokes hTenSeven hT
  subst m
  have hILowLabels : (I \ univ.map e).card = 8 := by simpa [H, hHLabels] using hILow
  have hWidthLabels : (K ∩ univ.map e).card = 7 := by simpa [H, hHLabels] using hWidth
  have hLeavesLabels : 3 ≤ (K ∩ univ.map e ∩ V).card := by simpa [H, hHLabels] using hLeaves
  obtain ⟨hGain, hLabelWidth, hLabelLeaves⟩ :=
    three_t_labelled_source_projection e I K V hVLabels hI hILowLabels hWidthLabels hLeavesLabels
  have hOldMate : e 10 ∈ I :=
    mem_filter.mpr ⟨mem_univ _, (hEdges 3 10).mp (by decide)⟩
  exact three_t_contradiction_from_ambient_receiver e I K V W hEdges hChain hGain hOld
    hKInd hOldMate hLabelWidth hLabelLeaves hGood hVLabels hHLabels hV hVW hH hx ha hb
    hDegree hSpokes hHigh hLow hLeafGrade hLeafDegree hLeafSpokes hNonmarkSpokes ha6 hb6
    hMax (fun S hSI hSL => (hFloor S hSI hSL).2)

end Erdos151.Order67
