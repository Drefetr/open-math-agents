import Order67ElevenHighTwelveIsolatedBudget

/-! Local row exclusions for seven or more isolated eight-spoke highs. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem isolated_cut_counts {A I : Finset (Fin 67)} (hAH : A ⊆ H)
    {u : Fin 67} (hu : u ∈ A) (huI : u ∉ I) :
    (I ∩ A).card + (I ∩ (H \ A)).card = (I ∩ H).card ∧
    ((H \ I) \ A).card + (I ∩ (H \ A)).card = H.card - A.card ∧
    (I ∩ A).card ≤ A.card - 1 := by
  have hUnion : (I ∩ A) ∪ (I ∩ (H \ A)) = I ∩ H := by
    ext v
    simp only [mem_union, mem_inter, mem_sdiff]
    have h := fun hv : v ∈ A => hAH hv
    tauto
  have hDis : Disjoint (I ∩ A) (I ∩ (H \ A)) :=
    disjoint_left.mpr fun _ hv hw => (mem_sdiff.mp (mem_inter.mp hw).2).2 (mem_inter.mp hv).2
  have hPartition := card_union_of_disjoint hDis
  rw [hUnion] at hPartition
  have hOut : (H \ I) \ A = (H \ A) \ I := by
    ext v
    simp only [mem_sdiff]
    tauto
  have hOther := card_sdiff_add_card_inter (H \ A) I
  rw [← hOut, inter_comm (H \ A) I, card_sdiff_of_subset hAH] at hOther
  have hChosen : I ∩ A ⊆ A.erase u := by
    intro v hv
    exact mem_erase.mpr ⟨fun h => huI (h ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩
  have hK := card_le_card hChosen
  rw [card_erase_of_mem hu] at hK
  exact ⟨hPartition.symm, hOther, hK⟩

private theorem three_other_high_crossing_cap {s y : Nat} (h : y + s ≤ 3) :
    2 * s + y * min 2 s ≤ 3 * s + 1 := by
  have hSmall : s ≤ 3 := by omega
  interval_cases s <;> simp <;> omega

private theorem four_other_high_crossing_cap {s y : Nat} (h : y + s ≤ 4) :
    2 * s + y * min 2 s ≤ 3 * s + 2 := by
  have hSmall : s ≤ 4 := by omega
  interval_cases s <;> simp <;> omega

open Classical in
theorem Context.impossible_of_many_isolated_eight_spoke_highs
    (c : Context G H) (hAlpha : G.indepNum ≤ 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    (hCount : 7 ≤ (H.filter fun v => spokes G H v = 8).card)
    (hMax : G.indepNum ≤ 11 ∨ 8 ≤ (H.filter fun v => spokes G H v = 8).card) : False := by
  let A := H.filter fun v => spokes G H v = 8
  change 7 ≤ A.card at hCount
  obtain ⟨u, huA⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨hu, hu8⟩ := mem_filter.mp huA
  let C := (lows H).filter (Bare G u)
  have hC : C.card = 8 := hu8
  have hInd : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hCL : C ⊆ lows H := filter_subset _ _
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  obtain ⟨hSize, hLost, _⟩ := enlargement_chain_bounds hChain
  have hUpper := hI.card_le_indepNum
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  obtain ⟨huI, hRetain⟩ := retained_center_contact hOld hI hChain (by omega)
  have hKept : C ∩ I ⊆ (I \ H).filter (Bare G u) := by
    intro v hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hv).2,
      (mem_sdiff.mp (hCL (mem_inter.mp hv).1)).2⟩, hOld v (mem_inter.mp hv).1⟩
  have hQ : 8 - m ≤ bareContacts G (I \ H) u := by
    have hCcut := card_sdiff_add_card_inter C I
    have h := card_le_card hKept
    change (C ∩ I).card ≤ bareContacts G (I \ H) u at h
    omega
  have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  have hOrd := ordinary_local_deficit_private_excess_bound (P := ∅) c.fourFree
    hI hLocal (empty_subset _) (by simp) (fun v _ => c.degree v)
  have hMin : 9 ≤ I.card := by omega
  have hWidth := low_chain_high_bound hCL hChain
  have hMark := c.eight_spoke_isolated_marked_cap hSpokes hIsolated hI
    (mem_sdiff.mpr ⟨hu, huI⟩) hu8
  obtain ⟨hParts, hOther, _⟩ := isolated_cut_counts (H := H) (A := A) (I := I)
    (filter_subset _ _) huA huI
  have hEleven := c.eleven
  have hOtherCap : ((H \ I) \ A).card + (I ∩ (H \ A)).card ≤ 4 := by omega
  have hCross := four_other_high_crossing_cap hOtherCap
  change effective G I + bareContacts G (I \ H) u ≤
    5 * I.card + 3 * (I ∩ A).card + 2 * (I ∩ (H \ A)).card + 2 +
      ((H \ I) \ A).card * min 2 (I ∩ (H \ A)).card at hMark
  have hFloor := c.local_rank_floor hI hLocal hMin (by omega)
  have hCases : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 ∨ I.card = 12 := by omega
  rcases hCases with h | h | h | h
  · simp [rankFloor, h] at hFloor
    omega
  · simp [rankFloor, h] at hFloor
    omega
  · simp [rankFloor, h] at hFloor
    omega
  · simp [rankFloor, h] at hFloor
    have hOtherThree : ((H \ I) \ A).card + (I ∩ (H \ A)).card ≤ 3 := by
      rcases hMax with hSmall | hEight
      · omega
      · change 8 ≤ A.card at hEight
        omega
    have hCrossThree := three_other_high_crossing_cap hOtherThree
    omega

open Classical in
theorem Context.twelve_impossible_of_at_least_eight_isolated_eight_spoke_highs
    (c : Context G H) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    (hCount : 8 ≤ (H.filter fun v => spokes G H v = 8).card) : False :=
  c.impossible_of_many_isolated_eight_spoke_highs hAlpha.le hSpokes hIsolated
    ((by decide : 7 ≤ 8).trans hCount) (Or.inr hCount)

#print axioms Context.impossible_of_many_isolated_eight_spoke_highs
#print axioms Context.twelve_impossible_of_at_least_eight_isolated_eight_spoke_highs

open Classical in
/-- For seven isolated eight-spoke highs, excludes all rows reached from a retained
low eight by one append or by a three-for-one swap. -/
theorem Context.twelve_no_near_row_of_seven_isolated (c : Context G H)
    (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    (hCount : (H.filter fun v => spokes G H v = 8).card = 7)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hRank : 9 ≤ J.card)
    (hWidth : (J ∩ H).card ≤ 2 * J.card - 17)
    (hRetain : 16 - J.card ≤ bareContacts G (J \ H) u) : False := by
  let A := H.filter fun v => spokes G H v = 8
  let L := (J \ H).filter (Bare G u)
  have huA : u ∈ A := mem_filter.mpr ⟨hu, hu8⟩
  have hL : L ⊆ J := (filter_subset _ _).trans sdiff_subset
  have hLcard : L.card = bareContacts G (J \ H) u := rfl
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hJ
  have hSize := (enlargement_chain_bounds hChain).1
  have hUpper := hI.card_le_indepNum
  have hWidthI := enlargement_chain_high_count (H := H) hChain
  have hKeep := enlargement_chain_retains_lows hChain (empty_subset J) hL (by simp)
  simp at hKeep
  have hInto : L ∩ I ⊆ (I \ H).filter (Bare G u) := by
    intro v hv
    obtain ⟨hvL, hvI⟩ := mem_inter.mp hv
    obtain ⟨hvJ, hvB⟩ := mem_filter.mp hvL
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvI, (mem_sdiff.mp hvJ).2⟩, hvB⟩
  have hQ : 16 - I.card ≤ bareContacts G (I \ H) u := by
    have h := card_le_card hInto
    change (L ∩ I).card ≤ bareContacts G (I \ H) u at h
    omega
  have huI : u ∉ I := by
    intro huI
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < ((I \ H).filter (Bare G u)).card by
      change 0 < bareContacts G (I \ H) u
      omega)
    obtain ⟨hvI, hvBare⟩ := mem_filter.mp hv
    exact hI huI (mem_sdiff.mp hvI).1 hvBare.1.ne hvBare.1
  have hMark := c.eight_spoke_isolated_marked_cap hSpokes hIsolated hI
    (mem_sdiff.mpr ⟨hu, huI⟩) hu8
  obtain ⟨hParts, hOther, _⟩ := isolated_cut_counts (H := H) (A := A) (I := I)
    (filter_subset _ _) huA huI
  have hOtherExact : ((H \ I) \ A).card + (I ∩ (H \ A)).card = 4 := by
    have := c.eleven
    change A.card = 7 at hCount
    omega
  have hCross := four_other_high_crossing_cap hOtherExact.le
  change effective G I + bareContacts G (I \ H) u ≤
    5 * I.card + 3 * (I ∩ A).card + 2 * (I ∩ (H \ A)).card + 2 +
      ((H \ I) \ A).card * min 2 (I ∩ (H \ A)).card at hMark
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hCases : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 ∨ I.card = 12 := by omega
  rcases hCases with h | h | h | h <;> simp [rankFloor, h] at hFloor <;> omega

#print axioms Context.twelve_no_near_row_of_seven_isolated

end Erdos151.Order67.ElevenHighThirteen
