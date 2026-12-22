import Order67AtMostFiveHighCommon
import Order67OrdinaryTerminalBudget
import Order67SevenHighPairAvoidance

/-! Centered rank and equality arguments after the six-low-spoke bound. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
private theorem seven_highs_centered_nine_budget {G : SimpleGraph (Fin 67)}
    {H I : Finset (Fin 67)} {u : Fin 67} (hH : H.card = 7)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, bareContacts G (univ \ H) x ≤ 6)
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hu : u ∈ H \ I)
    (hFloor : 52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2) :
    let S := I ∩ H
    let q := bareContacts G (I \ H) u
    S.card + q ≤ 7 ∧
      (S.card + q = 7 → (∀ x ∈ S, bareContacts G (univ \ H) x = 6) ∧
        ∀ y ∈ (H \ I).erase u, 2 ≤ bareContacts G S y) := by
  dsimp only
  let charge (y : Fin 67) := if y ∈ ({u} : Finset (Fin 67)) then bareContacts G (I \ H) y
    else 2 - bareContacts G (I ∩ H) y
  have hBudget := bare_packing_marked_cap (H := H) {u} hI (fun x hx => hLow x (mem_sdiff.mp hx).2)
  change (∑ x ∈ I, bareDegree G x) + (∑ y ∈ H \ I, charge y) ≤ _ at hBudget
  have hOutCharge : (∑ y ∈ H \ I, charge y) = bareContacts G (I \ H) u +
      ∑ y ∈ (H \ I).erase u, (2 - bareContacts G (I ∩ H) y) := by
    rw [← sum_erase_add _ _ hu, add_comm]
    have hU : charge u = bareContacts G (I \ H) u := by simp [charge]
    rw [hU]
    congr 1
    exact sum_congr rfl fun y hy => by simp [charge, ne_of_mem_erase hy]
  rw [hOutCharge] at hBudget
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hPart : (I \ H).card + (I ∩ H).card = 9 := (card_sdiff_add_card_inter I H).trans hI9
  have hHighPart : (H \ I).card + (I ∩ H).card = 7 := by
    simp [inter_comm I H, card_sdiff_add_card_inter, hH]
  have hSum : (∑ x ∈ I ∩ H, bareContacts G (univ \ H) x) ≤ 6 * (I ∩ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := I ∩ H) fun x hx => hSpokes x (mem_inter.mp hx).2)
  constructor
  · omega
  · intro hEq
    have hSumEq : (∑ x ∈ I ∩ H, bareContacts G (univ \ H) x) = 6 * (I ∩ H).card := by omega
    have hShortage : (∑ y ∈ (H \ I).erase u, (2 - bareContacts G (I ∩ H) y)) = 0 := by omega
    refine ⟨?_, ?_⟩
    · intro x hx
      have hAtMost := hSpokes x (mem_inter.mp hx).2
      have hElse : (∑ y ∈ (I ∩ H).erase x, bareContacts G (univ \ H) y) ≤ 6 * ((I ∩ H).erase x).card := by
        simpa [Nat.mul_comm] using (sum_le_sum (s := (I ∩ H).erase x) fun y hy =>
          hSpokes y (mem_inter.mp (mem_of_mem_erase hy)).2)
      rw [card_erase_of_mem hx] at hElse
      have hSplit := sum_erase_add (I ∩ H) (bareContacts G (univ \ H)) hx
      have hPositive := card_pos.mpr ⟨x, hx⟩
      omega
    · intro y hy
      have := single_le_sum (s := (H \ I).erase u) (f := fun z => 2 - bareContacts G (I ∩ H) z)
        (fun _ _ => Nat.zero_le _) hy
      omega

open Classical in
private theorem seven_highs_bare_degree_le_eight {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} (hH : H.card = 7) (hAlpha : G.indepNum = 9)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, bareContacts G (univ \ H) x ≤ 6)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2) (u : Fin 67) :
    bareDegree G u ≤ 8 := by
  by_contra! hBig
  have hMax := bare_degree_le_independence_number G u
  have hB9 : bareDegree G u = 9 := by omega
  have huH : u ∈ H := by
    by_contra hu
    have := hLow u hu
    omega
  let B := univ.filter (Bare G u)
  have hSize : B.card = 9 := hB9
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have huOut : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hBudget := (seven_highs_centered_nine_budget hH hLow hSpokes hB hSize
    (mem_sdiff.mpr ⟨huH, huOut⟩) (hFloor B hB hSize)).1
  have hContact : bareContacts G B u = 9 := by
    change (B.filter (Bare G u)).card = 9
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2), hSize]
  have hPartition := bareContacts_partition (I := B) (H := H) (G := G) u
  have hSelected : bareContacts G (B ∩ H) u ≤ (B ∩ H).card := card_filter_le _ _
  omega

open Classical in
private theorem total_bare_degree_eq_low_add_high {G : SimpleGraph (Fin 67)}
    (H : Finset (Fin 67)) (x : Fin 67) :
    bareDegree G x = bareContacts G (univ \ H) x + bareContacts G H x := by
  simpa [bareDegree, bareContacts] using
    (bareContacts_partition (I := univ) (H := H) (G := G) x).symm

open Classical in
private theorem seven_high_grade_eight_shape {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} (hG : G.CliqueFree 4) (hH : H.card = 7)
    (hDegree : ∀ x, G.degree x ≤ 13) (hEight : ∀ x, bareDegree G x ≤ 8)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, bareContacts G (univ \ H) x ≤ 6)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2)
    {u : Fin 67} (hu8 : bareDegree G u = 8) :
    let X := (univ.filter (Bare G u)) ∩ H
    4 ≤ X.card ∧ (∀ x ∈ X, bareContacts G (univ \ H) x = 6) ∧
      ∀ y ∈ H \ insert u X, 2 ≤ bareContacts G X y := by
  let B := univ.filter (Bare G u)
  let X := B ∩ H
  have huH : u ∈ H := by
    by_contra hu
    have := hLow u hu
    omega
  have hB8 : B.card = 8 := hu8
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have huB : u ∉ B := fun hu => G.irrefl (mem_filter.mp hu).2.1
  have hBContacts : bareContacts G B u = 8 := by
    change (B.filter (Bare G u)).card = 8
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2), hB8]
  have hNonlocal : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hCharge := single_le_sum (s := univ \ B) (f := fun v => bareContacts G B v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huB⟩)
    have hBudget := ordinary_local_deficit_private_excess_bound hG hB hLocal (empty_subset _)
      (by simp) (fun x _ => hDegree x)
    simp only [card_empty, add_zero] at hBudget
    rw [hBContacts] at hCharge
    omega
  obtain ⟨I, hI, hIOrder, hLost⟩ := exists_ordinary_enlargement hB hNonlocal
  have hI9 : I.card = 9 := by omega
  have hRetained : 7 ≤ bareContacts G I u := by
    have hSub : B ∩ I ⊆ I.filter (Bare G u) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).2⟩
    have := card_le_card hSub
    have := card_sdiff_add_card_inter B I
    change 7 ≤ (I.filter (Bare G u)).card
    omega
  have huI : u ∉ I := by
    intro hu
    have hPos : 0 < (I.filter (Bare G u)).card := by change 0 < bareContacts G I u; omega
    obtain ⟨x, hx⟩ := card_pos.mp hPos
    obtain ⟨hxI, hux⟩ := mem_filter.mp hx
    exact hI hu hxI hux.1.ne hux.1
  let S := I ∩ H
  let q := bareContacts G (I \ H) u
  have hBudget := seven_highs_centered_nine_budget hH hLow hSpokes hI hI9
    (mem_sdiff.mpr ⟨huH, huI⟩) (hFloor I hI hI9)
  change S.card + q ≤ 7 ∧ _ at hBudget
  have hPartition : q + bareContacts G S u = bareContacts G I u := bareContacts_partition u
  have hSelected : bareContacts G S u ≤ S.card := card_filter_le _ _
  have hEqual : S.card + q = 7 := by omega
  have hAll := hBudget.2 hEqual
  have hSub : S ⊆ X := by
    have hFilter : S.filter (Bare G u) = S := eq_of_subset_of_card_le (filter_subset _ _) (by
      change S.card ≤ bareContacts G S u
      omega)
    intro x hx
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x, (mem_filter.mp (hFilter.symm ▸ hx)).2⟩,
      (mem_inter.mp hx).2⟩
  have hSame : S = X := by
    refine Subset.antisymm hSub ?_
    intro x hx
    obtain ⟨hxB, hxH⟩ := mem_inter.mp hx
    refine mem_inter.mpr ⟨?_, hxH⟩
    by_contra hxI
    have hxO : x ∈ (H \ I).erase u := mem_erase.mpr
      ⟨fun he => huB (he ▸ hxB), mem_sdiff.mpr ⟨hxH, hxI⟩⟩
    have hTwo := hAll.2 x hxO
    have hEmpty : S.filter (Bare G x) = ∅ := filter_false_of_mem fun y hy hyx =>
      hB hxB (mem_inter.mp (hSub hy)).1 hyx.1.ne hyx.1
    change 2 ≤ (S.filter (Bare G x)).card at hTwo
    simp [hEmpty] at hTwo
  have hExactSpokes : ∀ x ∈ X, bareContacts G (univ \ H) x = 6 := by
    rw [← hSame]
    exact hAll.1
  let O := H \ insert u X
  have hOther (y : Fin 67) (hy : y ∈ O) : 2 ≤ bareContacts G X y := by
    obtain ⟨hyH, hyOut⟩ := mem_sdiff.mp hy
    have hyI : y ∉ I := fun hyI => hyOut (mem_insert_of_mem (hSub (mem_inter.mpr ⟨hyI, hyH⟩)))
    have hyu : y ≠ u := fun he => hyOut (he ▸ mem_insert_self _ _)
    rw [← hSame]
    exact hAll.2 y (mem_erase.mpr ⟨hyu, mem_sdiff.mpr ⟨hyH, hyI⟩⟩)
  have hOCard : O.card + (X.card + 1) = 7 := by
    have hIn : insert u X ⊆ H := insert_subset huH inter_subset_right
    have huX : u ∉ X := fun h => huB (mem_inter.mp h).1
    have hSum := card_sdiff_add_card_inter H (insert u X)
    rw [inter_eq_right.mpr hIn, card_insert_of_notMem huX, hH] at hSum
    exact hSum
  have hUpper (x : Fin 67) (hx : x ∈ X) : bareContacts G O x ≤ 1 := by
    have hux := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxu : Bare G x u := ⟨hux.1.symm, fun ⟨z, hz1, hz2⟩ => hux.2 ⟨z, hz2, hz1⟩⟩
    have hContact : 0 < bareContacts G (H ∩ insert u X) x :=
      card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_inter.mpr ⟨huH, mem_insert_self _ _⟩, hxu⟩⟩
    have hDegrees := total_bare_degree_eq_low_add_high (G := G) H x
    have hPartition : bareContacts G O x + bareContacts G (H ∩ insert u X) x = bareContacts G H x :=
      bareContacts_partition x
    have hSpoke := hExactSpokes x hx
    have := hEight x
    omega
  have hSumUpper : (∑ x ∈ X, bareContacts G O x) ≤ X.card := by
    simpa using (sum_le_sum (s := X) hUpper)
  have hSumLower : 2 * O.card ≤ ∑ y ∈ O, bareContacts G X y := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := O) hOther)
  rw [← sum_bareContacts_comm X O] at hSumLower
  exact ⟨by change 4 ≤ X.card; omega, hExactSpokes, hOther⟩

open Classical in
/-- With seven highs at independence nine, six low spokes at every high
force all bare degrees at most seven. -/
theorem seven_highs_bare_degree_le_seven_of_six_low_spokes {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} (hG : G.CliqueFree 4) (hH : H.card = 7) (hAlpha : G.indepNum = 9)
    (hDegree : ∀ x, G.degree x ≤ 13) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, bareContacts G (univ \ H) x ≤ 6)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2) (u : Fin 67) :
    bareDegree G u ≤ 7 := by
  by_contra! hBig
  have hEight := seven_highs_bare_degree_le_eight hH hAlpha hLow hSpokes hFloor
  have hu8 : bareDegree G u = 8 := by have := hEight u; omega
  have huH : u ∈ H := by
    by_contra hu
    have := hLow u hu
    omega
  let X := (univ.filter (Bare G u)) ∩ H
  have huX : u ∉ X := fun h => G.irrefl (mem_filter.mp (mem_inter.mp h).1).2.1
  have hXI : G.IsIndepSet X :=
    (bareNeighbors_independent G univ u).mono (coe_subset.mpr inter_subset_left)
  have hXShape := seven_high_grade_eight_shape hG hH hDegree hEight hLow hSpokes hFloor hu8
  change 4 ≤ X.card ∧ (∀ x ∈ X, bareContacts G (univ \ H) x = 6) ∧
    (∀ y ∈ H \ insert u X, 2 ≤ bareContacts G X y) at hXShape
  have hXSub : X ⊆ H.erase u := fun x hx => mem_erase.mpr
    ⟨fun he => huX (he ▸ hx), (mem_inter.mp hx).2⟩
  have hErase : (H.erase u).card = 6 := by rw [card_erase_of_mem huH, hH]
  have hFull : X = H.erase u := by
    apply eq_of_subset_of_card_le hXSub
    by_contra! hSmall
    have hIn : insert u X ⊆ H := insert_subset huH inter_subset_right
    have hOutside : 0 < (H \ insert u X).card := by
      rw [card_sdiff_of_subset hIn, card_insert_of_notMem huX, hH]
      omega
    obtain ⟨y, hy⟩ := card_pos.mp hOutside
    have hyH := (mem_sdiff.mp hy).1
    have hyu : y ≠ u := fun he => (mem_sdiff.mp hy).2 (he ▸ mem_insert_self _ _)
    have hPos : 0 < (X.filter (Bare G y)).card := by
      have := hXShape.2.2 y hy
      change 0 < bareContacts G X y
      omega
    obtain ⟨x, hx⟩ := card_pos.mp hPos
    obtain ⟨hxX, hyx⟩ := mem_filter.mp hx
    have hux := (mem_filter.mp (mem_inter.mp hxX).1).2
    have hxu : Bare G x u := ⟨hux.1.symm, fun ⟨z, hz1, hz2⟩ => hux.2 ⟨z, hz2, hz1⟩⟩
    have hxy : Bare G x y := ⟨hyx.1.symm, fun ⟨z, hz1, hz2⟩ => hyx.2 ⟨z, hz2, hz1⟩⟩
    have hPair : ({u, y} : Finset (Fin 67)) ⊆ H.filter (Bare G x) :=
      insert_subset (mem_filter.mpr ⟨huH, hxu⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hyH, hxy⟩))
    have hLower := card_le_card hPair
    rw [card_pair hyu.symm] at hLower
    change 2 ≤ bareContacts G H x at hLower
    have hSpoke := hXShape.2.1 x hxX
    have hSplit := total_bare_degree_eq_low_add_high (G := G) H x
    have hx8 : bareDegree G x = 8 := by have := hEight x; omega
    have hFour := (seven_high_grade_eight_shape hG hH hDegree hEight hLow hSpokes hFloor hx8).1
    have hEq : (univ.filter (Bare G x)) ∩ H = H.filter (Bare G x) := by
      ext z
      simp [and_comm]
    rw [hEq] at hFour
    change 4 ≤ bareContacts G H x at hFour
    omega
  have hX6 : X.card = 6 := by rw [hFull, hErase]
  obtain ⟨v, hv, w, hw, hvw⟩ := one_lt_card.mp (show 1 < X.card by omega)
  have hvH := (mem_inter.mp hv).2
  have hwH := (mem_inter.mp hw).2
  have hNoBare : ¬ Bare G v w := fun h => hXI hv hw hvw h.1
  have huv := (mem_filter.mp (mem_inter.mp hv).1).2
  have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨z, hz1, hz2⟩ => huv.2 ⟨z, hz2, hz1⟩⟩
  let N := (univ \ H).filter (Bare G v)
  have hN6 : N.card = 6 := hXShape.2.1 v hv
  obtain ⟨L, hLN, hL5⟩ := exists_subset_card_eq (show 5 ≤ N.card by omega)
  let C := insert u L
  have hLowL : L ⊆ univ \ H := hLN.trans (filter_subset _ _)
  have huL : u ∉ L := fun h => (mem_sdiff.mp (hLowL h)).2 huH
  have hC6 : C.card = 6 := by rw [show C = insert u L by rfl, card_insert_of_notMem huL, hL5]
  have hCInt : C ∩ H = {u} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxC, hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxC with rfl | hxL
      · exact mem_singleton_self _
      · exact ((mem_sdiff.mp (hLowL hxL)).2 hxH).elim
    · intro hx
      have hxU := mem_singleton.mp hx
      exact mem_inter.mpr ⟨hxU.symm ▸ mem_insert_self _ _, hxU.symm ▸ huH⟩
  have hNeighbors (x : Fin 67) (hx : x ∈ C) : Bare G v x := by
    rcases mem_insert.mp hx with h | hxL
    · exact h.symm ▸ hvu
    · exact (mem_filter.mp (hLN hxL)).2
  obtain ⟨I, hI, hI9, hvI, hwI⟩ := seven_high_pair_avoidable_from_six_bare_neighbors hG hDegree hH
    hvH hwH hvw hNoBare hC6 hNeighbors hLow (Or.inr ⟨fun x _ => hEight x, by simp [hCInt], by simp [hCInt]⟩) hFloor
  let S := I ∩ H
  have hFloorI := hFloor I hI hI9
  have hPart : (I \ H).card + S.card = 9 := (card_sdiff_add_card_inter I H).trans hI9
  have huI : u ∉ I := by
    intro huI
    have hSub : S ⊆ {u} := by
      intro x hx
      obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
      refine mem_singleton.mpr ?_
      by_contra hxNe
      have hxX : x ∈ X := hFull.symm ▸ mem_erase.mpr ⟨hxNe, hxH⟩
      have hux := (mem_filter.mp (mem_inter.mp hxX).1).2.1
      exact hI huI hxI hux.ne hux
    have hCard := card_le_card hSub
    rw [card_singleton] at hCard
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    have hCap := independent_bare_sum_high_low_cap (I := I) hLow (fun x _ => hEight x)
    change _ ≤ 5 * (I \ H).card + 8 * S.card at hCap
    omega
  have hSubX : S ⊆ X := fun x hx => hFull.symm ▸ mem_erase.mpr
    ⟨fun he => huI (he ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
  have hWidth : S.card ≤ 4 := by
    have hSub : S ⊆ (X.erase v).erase w := fun x hx => mem_erase.mpr
      ⟨fun he => hwI (he ▸ (mem_inter.mp hx).1), mem_erase.mpr
        ⟨fun he => hvI (he ▸ (mem_inter.mp hx).1), hSubX hx⟩⟩
    have hCard := card_le_card hSub
    rw [card_erase_of_mem (mem_erase.mpr ⟨hvw.symm, hw⟩), card_erase_of_mem hv, hX6] at hCard
    exact hCard
  let Y := H \ I
  have huY : u ∈ Y := mem_sdiff.mpr ⟨huH, huI⟩
  have hCross : (∑ y ∈ Y, min (bareContacts G S y) 2) ≤ 2 := by
    have hZero (y : Fin 67) (hy : y ∈ Y) (hyu : y ≠ u) : bareContacts G S y = 0 := by
      have hyX : y ∈ X := hFull.symm ▸ mem_erase.mpr ⟨hyu, (mem_sdiff.mp hy).1⟩
      change (S.filter (Bare G y)).card = 0
      rw [filter_false_of_mem (fun x hx hyx => hXI hyX (hSubX hx) hyx.1.ne hyx.1), card_empty]
    rw [sum_eq_single_of_mem u huY (fun y hy hyu => by simp [hZero y hy hyu])]
    exact min_le_right _ _
  have hLowSum : (∑ x ∈ I \ H, bareDegree G x) ≤ 5 * (I \ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := I \ H) fun x hx => hLow x (mem_sdiff.mp hx).2)
  have hSpokeSum : (∑ x ∈ S, bareContacts G (univ \ H) x) ≤ 6 * S.card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := S) fun x hx => hSpokes x (mem_inter.mp hx).2)
  have hCap := effective_sum_le_capped_high_contacts (H := H) hI
  change _ ≤ _ + (∑ x ∈ S, bareContacts G (univ \ H) x) + (∑ y ∈ Y, min (bareContacts G S y) 2) at hCap
  omega

#print axioms seven_highs_bare_degree_le_seven_of_six_low_spokes

end Erdos151.Order67
