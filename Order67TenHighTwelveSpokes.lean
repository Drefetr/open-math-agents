import Order67TenHighTwelveInitial

/-! Closing the nine-spoke case at ordinary independence twelve. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- Retained low neighbors charge the marked center of a successor. -/
theorem retained_low_spokes_of_chain {C B I : Finset (Fin 67)} {u : Fin 67} {m : Nat}
    (hCL : C ⊆ lows H) (hCB : C ⊆ B) (hOld : ∀ v ∈ C, Bare G u v)
    (hI : G.IsIndepSet I) (hChain : EnlargementChain B I m) (hSmall : m < C.card) :
    u ∉ I ∧ C.card - m ≤ bareContacts G (I \ H) u := by
  have hLoss := (enlargement_chain_bounds hChain).2.1
  have hSub : C \ I ⊆ B \ I := fun v hv =>
    mem_sdiff.mpr ⟨hCB (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩
  have hLost := (card_le_card hSub).trans hLoss
  have hCut := card_sdiff_add_card_inter C I
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (C ∩ I).card by omega)
  have huw := hOld w (mem_inter.mp hw).1
  refine ⟨fun huI => hI huI (mem_inter.mp hw).2 huw.1.ne huw.1, ?_⟩
  have hRetain : C.card - m ≤ (C ∩ I).card := by omega
  refine hRetain.trans (card_le_card ?_)
  intro v hv
  obtain ⟨hvC, hvI⟩ := mem_inter.mp hv
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvI, (mem_sdiff.mp (hCL hvC)).2⟩, hOld v hvC⟩

open Classical in
/-- Spoke shortfalls add to the selected spoke sum to give its cap. -/
theorem spoke_sum_add_shortfall {I : Finset (Fin 67)} {s : Nat}
    (hCap : ∀ v ∈ I ∩ H, spokes G H v ≤ s) :
    (∑ v ∈ I ∩ H, spokes G H v) + (∑ v ∈ I ∩ H, (s - spokes G H v)) =
      s * (I ∩ H).card := by
  rw [← sum_add_distrib]
  calc
    _ = ∑ _v ∈ I ∩ H, s := sum_congr rfl fun v hv => Nat.add_sub_of_le (hCap v hv)
    _ = _ := by simp [Nat.mul_comm]

open Classical in
theorem bareContacts_mono_of_subset {S T : Finset (Fin 67)} (h : S ⊆ T) (v : Fin 67) :
    bareContacts G S v ≤ bareContacts G T v := card_le_card (filter_subset_filter _ h)

open Classical in
private theorem Context.twelve_nine_spoke_deficit_high_degree (c : Context G H)
    (hAlpha : G.indepNum = 12) {v : Fin 67} (hv : v ∈ H) (hLower : 7 ≤ spokes G H v) :
    bareContacts G H v ≤ 2 * (9 - spokes G H v) := by
  have hUpper := c.twelve_spokes_nine hAlpha v hv
  have hSplit := bare_grade_spoke_partition (G := G) (H := H) v
  have hGrade := (bare_degree_le_independence_number G v).trans_eq hAlpha
  have hCases : spokes G H v = 7 ∨ spokes G H v = 8 ∨ spokes G H v = 9 := by omega
  rcases hCases with hSeven | hEight | hNine
  · have hNot12 : bareDegree G v ≠ 12 := by
      intro h12
      have := c.twelve_grade_twelve_spokes_le_four hAlpha hv h12
      omega
    omega
  · have := c.twelve_eight_spokes_grade_le_ten hAlpha hv hEight
    omega
  · have := c.twelve_nine_spokes_grade hAlpha hv hNine
    omega

open Classical in
private theorem Context.twelve_nine_center_late_row_impossible (c : Context G H)
    (hAlpha : G.indepNum = 12) {I : Finset (Fin 67)} {u : Fin 67} {m : Nat}
    (hm : m = 2 ∨ m = 3) (hI : G.IsIndepSet I) (hu : u ∈ H \ I)
    (hSize : I.card = 9 + m) (hWidth : (I ∩ H).card ≤ 2 * m)
    (hContact : 9 - m ≤ bareContacts G (I \ H) u)
    (hFloor : rankFloor I.card ≤ effective G I) : False := by
  let S := I ∩ H
  let U := (H \ I).erase u
  let deficit := ∑ v ∈ S, (9 - spokes G H v)
  let shortage := ∑ v ∈ U, (2 - bareContacts G S v)
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  change (I \ H).card + S.card = I.card at hPart
  change (H \ I).card + S.card = 10 at hHigh
  change S.card ≤ 2 * m at hWidth
  have hUCard : U.card = (H \ I).card - 1 := card_erase_of_mem hu
  have hDef := spoke_sum_add_shortfall (I := I) (s := 9)
    (fun v hv => c.twelve_spokes_nine hAlpha v (mem_inter.mp hv).2)
  have hMark := c.marked_spoke_budget hI hu
  change (∑ v ∈ S, spokes G H v) + deficit = 9 * S.card at hDef
  change effective G I + bareContacts G (I \ H) u + shortage ≤
    5 * (I \ H).card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hMark
  have hFew : deficit + shortage ≤ 2 := by
    rcases hm with rfl | rfl <;> simp [hSize, rankFloor] at hFloor <;> omega
  have hAt (v : Fin 67) (hv : v ∈ S) : bareContacts G U v ≤ 2 * (9 - spokes G H v) := by
    have hOne : 9 - spokes G H v ≤ deficit := single_le_sum
      (fun w _ => Nat.zero_le (9 - spokes G H w)) hv
    have hLower : 7 ≤ spokes G H v := by omega
    exact (bareContacts_mono_of_subset ((erase_subset _ _).trans sdiff_subset) v).trans
      (c.twelve_nine_spoke_deficit_high_degree hAlpha (mem_inter.mp hv).2 hLower)
  have hSupply : (∑ v ∈ U, bareContacts G S v) ≤ 2 * deficit := by
    change (∑ v ∈ U, bareContacts G S v) ≤ 2 * ∑ v ∈ S, (9 - spokes G H v)
    rw [sum_bareContacts_comm (G := G) U S, mul_sum]
    exact sum_le_sum hAt
  have hDemand := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S U
  change (∑ v ∈ U, bareContacts G S v) + shortage = 2 * U.card + _ at hDemand
  rcases hm with rfl | rfl <;> omega

open Classical in
/-- Every high has at most eight bare low neighbors at independence twelve. -/
theorem Context.twelve_spokes_eight (c : Context G H) (hAlpha : G.indepNum = 12) :
    ∀ u ∈ H, spokes G H u ≤ 8 := by
  intro u hu
  by_contra! hLarge
  let C := (lows H).filter (Bare G u)
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hC9 : C.card = 9 := by
    change spokes G H u = 9
    have := c.twelve_spokes_nine hAlpha u hu
    omega
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hC
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := low_chain_high_bound hCL hChain
  have hMax := hI.card_le_indepNum
  have hSize : I.card = 9 + m := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hRaw := c.retained_raw_budget (s := 12) hOld hI hChain (by omega)
    (fun v _ => (bare_degree_le_independence_number G v).trans hAlpha.le)
  rw [hC9] at hRaw
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm with rfl | rfl | hLate
  · simp [hSize, rankFloor] at hFloor
    omega
  · simp [hSize, rankFloor] at hFloor
    omega
  · obtain ⟨huI, hContact⟩ := retained_low_spokes_of_chain hCL (Subset.refl C) hOld hI hChain (by omega)
    rw [hC9] at hContact
    exact c.twelve_nine_center_late_row_impossible hAlpha hLate hI (mem_sdiff.mpr ⟨hu, huI⟩)
      hSize hWidth hContact hFloor

#print axioms Context.twelve_spokes_eight

end
end Erdos151.Order67.TenHighThirteen
