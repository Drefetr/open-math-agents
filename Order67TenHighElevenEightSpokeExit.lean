import Order67TenHighTwelveRigidity

/-! The eight-spoke exit at independence eleven after eight-spoke rigidity. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem Context.eleven_six_spoke_grade_ten_impossible_after_rigidity (c : Context G H)
    (hAlpha : G.indepNum = 11) (hSpoke : ∀ v ∈ H, spokes G H v ≤ 8)
    (hPure : ∀ v ∈ H, spokes G H v = 8 → bareDegree G v = 8)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 9)
    {u : Fin 67} (hu : u ∈ H) (hu6 : spokes G H u = 6)
    (hu10 : bareDegree G u = 10) : False := by
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  let S := B ∩ H
  let U := (H \ B).erase u
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB10 : B.card = 10 := hu10
  have hC6 : C.card = 6 := hu6
  have hCL : C ⊆ lows H := filter_subset _ _
  have hCB : C ⊆ B := bare_center_low_subset u
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  have hWidth := bare_neighborhood_width (G := G) (H := H) u
  change S.card + spokes G H u = bareDegree G u at hWidth
  have hS4 : S.card = 4 := by omega
  have hSmall (v : Fin 67) (hv : v ∈ S) : spokes G H v ≤ 7 :=
    bare_neighbor_spokes_le_of_isolated_top hu (mem_filter.mp (mem_inter.mp hv).1).2
      (hSpoke v (mem_inter.mp hv).2) (hPure v (mem_inter.mp hv).2)
  have hLocal : OrdinaryLocal G B := by
    by_contra hNot
    obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hB hNot
    have hI11 : I.card = 11 := by have := hStep.size; omega
    have hChain : EnlargementChain B I 1 := .step hStep.size hStep.lost (.refl I)
    have hWidthI := enlargement_chain_high_count (H := H) hChain
    change (I ∩ H).card + (S \ I).card ≤ S.card + 2 * 1 at hWidthI
    obtain ⟨huI, hKeep⟩ := retained_low_spokes_of_chain hCL hCB hOld hI hChain (by omega)
    have hDef := retained_high_shortfall_of_chain (A := S) (H := H) inter_subset_left
      inter_subset_right hSmall hChain
    have hMark := c.marked_spoke_shortfall_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
      (s := 8) (fun v hv => hSpoke v (mem_inter.mp hv).2)
    have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hI
      (ordinary_local_of_maximum_independent hI (hI11.trans hAlpha.symm)) hI11
    change 74 ≤ effective G I at hFloor
    have hIHigh := c.high_partition I
    have hIPart := card_sdiff_add_card_inter I H
    omega
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hB hLocal hB10
  change 63 ≤ effective G B at hFloor
  obtain ⟨huB, hKeep⟩ := retained_low_spokes_of_chain hCL hCB hOld hB (.refl B) (by omega)
  have huOut : u ∈ H \ B := mem_sdiff.mpr ⟨hu, huB⟩
  let deficit := ∑ v ∈ S, (7 - spokes G H v)
  let shortage := ∑ v ∈ U, (2 - bareContacts G S v)
  have hMark := c.marked_spoke_shortfall_budget hB huOut (s := 7) hSmall
  change effective G B + bareContacts G (B \ H) u + deficit + shortage ≤
    5 * (B \ H).card + 7 * S.card + 2 * (H \ B).card at hMark
  have hPart := card_sdiff_add_card_inter B H
  have hHigh := c.high_partition B
  change (B \ H).card + S.card = B.card at hPart
  change (H \ B).card + S.card = 10 at hHigh
  have hFew : deficit + shortage ≤ 1 := by omega
  have hU5 : U.card = 5 := by
    have hCard := card_erase_of_mem huOut
    change U.card = (H \ B).card - 1 at hCard
    omega
  have hAt (v : Fin 67) (hv : v ∈ S) :
      bareContacts G U v ≤ 1 + 2 * (7 - spokes G H v) := by
    have hvH := (mem_inter.mp hv).2
    have huv := (mem_filter.mp (mem_inter.mp hv).1).2
    have hvu : Bare G v u :=
      ⟨huv.1.symm, fun ⟨z, hzv, hzu⟩ => huv.2 ⟨z, hzu, hzv⟩⟩
    have hSub : insert u U ⊆ H := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hu
      · exact (mem_sdiff.mp (mem_of_mem_erase hz)).1
    have hUse := bareContacts_mono_of_subset (G := G) hSub v
    have hCard : bareContacts G (insert u U) v = bareContacts G U v + 1 := by
      have hNot : u ∉ U.filter (Bare G v) := fun h => ne_of_mem_erase (mem_filter.mp h).1 rfl
      simp [bareContacts, filter_insert, hvu, hNot]
    rw [hCard] at hUse
    have hDef : 7 - spokes G H v ≤ deficit :=
      single_le_sum (s := S) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _) hv
    have hSplit := bare_grade_spoke_partition (G := G) (H := H) v
    have hBound := hGrade v hvH
    have hSmallV := hSmall v hv
    by_cases hV7 : spokes G H v = 7
    · have := hSeven v hvH hV7
      omega
    omega
  have hSupply : (∑ v ∈ S, bareContacts G U v) ≤ S.card + 2 * deficit := by
    have hSum := sum_le_sum hAt
    simpa [sum_add_distrib, ← mul_sum] using hSum
  have hDemand := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S U
  rw [sum_bareContacts_comm (G := G) U S] at hDemand
  change (∑ v ∈ S, bareContacts G U v) + shortage = 2 * U.card + _ at hDemand
  omega

open Classical in
theorem Context.eleven_spokes_at_most_seven_of_rigidity (c : Context G H)
    (hAlpha : G.indepNum = 11)
    (hSpoke : ∀ v ∈ H, spokes G H v ≤ 8)
    (hPure : ∀ v ∈ H, spokes G H v = 8 → bareDegree G v = 8)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 9)
    {u : Fin 67} (hu : u ∈ H) : spokes G H u ≤ 7 := by
  by_contra! hLarge
  let C := (lows H).filter (Bare G u)
  have hC8 : C.card = 8 := by
    have hUpper := hSpoke u hu
    change C.card ≤ 8 at hUpper
    change 7 < C.card at hLarge
    omega
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hCL : C ⊆ lows H := filter_subset _ _
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hC
  have hBounds := enlargement_chain_bounds hChain
  have hMax := hI.card_le_indepNum
  have hSize : I.card = 8 + m := by omega
  have hWidth := low_chain_high_bound hCL hChain
  obtain ⟨huI, hKeep⟩ := retained_low_spokes_of_chain hCL (Subset.refl C) hOld hI hChain (by omega)
  have hMark := c.marked_spoke_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
  have hCombined := c.effective_grade_spoke_sum hI huI
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hAt (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v + spokes G H v ≤ 16 := by
    have hvH := (mem_inter.mp hv).2
    have hS := hSpoke v hvH
    have hG := hGrade v hvH
    by_cases hEight : spokes G H v = 8
    · have := hPure v hvH hEight
      omega
    by_cases hV7 : spokes G H v = 7
    · have := hSeven v hvH hV7
      omega
    omega
  have hSum := sum_le_sum (s := I ∩ H) (g := fun _ => 16) hAt
  rw [sum_const, smul_eq_mul] at hSum
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm with rfl | rfl | rfl | rfl
  · obtain ⟨_, hAll⟩ := retained_center_contact hOld hI hChain (by omega)
    have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    have hOrd := ordinary_local_deficit_private_excess_bound (P := ∅) c.fourFree
      hI hLocal (empty_subset _) (by simp) (fun v _ => c.degree v)
    omega
  · have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal (by omega)
    change 52 ≤ effective G I at hFloor
    have hRaw := c.retained_raw_budget (s := 10) hOld hI hChain (by omega)
      (fun v hv => hGrade v (mem_inter.mp hv).2)
    omega
  · have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal (by omega)
    change 63 ≤ effective G I at hFloor
    have hWidth4 : (I ∩ H).card = 4 := by omega
    have hSpoke27 : (∑ v ∈ I ∩ H, spokes G H v) = 27 := by omega
    have hEq : (∑ v ∈ I ∩ H, (bareDegree G v + spokes G H v)) = 64 := by omega
    obtain ⟨v, hv, hvSmall⟩ : ∃ v ∈ I ∩ H, spokes G H v ≤ 6 := by
      by_contra! hNo
      have hMin := sum_le_sum (s := I ∩ H) (f := fun _ => 7) (fun v hv => hNo v hv)
      rw [sum_const, smul_eq_mul, hWidth4, hSpoke27] at hMin
      omega
    have hvH := (mem_inter.mp hv).2
    have hRest := sum_le_sum (s := (I ∩ H).erase v) (g := fun _ => 16)
      (fun w hw => hAt w (mem_of_mem_erase hw))
    rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hWidth4] at hRest
    have hDel := sum_erase_add (I ∩ H) (fun w => bareDegree G w + spokes G H w) hv
    have hVGrade := hGrade v hvH
    exact c.eleven_six_spoke_grade_ten_impossible_after_rigidity hAlpha hSpoke hPure
      hGrade hSeven hvH (by omega) (by omega)
  · have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal (by omega)
    change 74 ≤ effective G I at hFloor
    omega

end

#print axioms Context.eleven_spokes_at_most_seven_of_rigidity

end Erdos151.Order67.TenHighThirteen
