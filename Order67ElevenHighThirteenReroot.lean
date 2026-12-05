import Order67ElevenHighThirteenInitial
import Order67TenHighTwelveGradeCaps

/-! Re-rooting at an eight-spoke high of grade ten forces five nine-spoke highs. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.thirteen_grade_ten_eight_spokes_forces_five_nine_spokes (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpoke : ∀ v ∈ H, spokes G H v ≤ 9)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 12)
    (hAdded : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 18)
    (hEqType : ∀ v ∈ H, bareDegree G v + spokes G H v = 18 →
      8 ≤ spokes G H v)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hu10 : bareDegree G u = 10) :
    (H.filter (fun v => spokes G H v = 9)).card = 5 := by
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  let A := B ∩ H
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB10 : B.card = 10 := hu10
  have hC8 : C.card = 8 := hu8
  have hCL : C ⊆ lows H := filter_subset _ _
  have hCB : C ⊆ B := filter_subset_filter _ (subset_univ _)
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  have hAll (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have hA2 : A.card = 2 := by
    have hWidth := TenHighThirteen.bare_neighborhood_width (G := G) (H := H) u
    change A.card + spokes G H u = bareDegree G u at hWidth
    omega
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hB
  let S := I ∩ H
  let U := (H \ I).erase u
  let δ := ∑ v ∈ S, (9 - spokes G H v)
  let shortage := ∑ v ∈ U, (2 - bareContacts G S v)
  have hBounds := enlargement_chain_bounds hChain
  have hMax := hI.card_le_indepNum
  have hSize : I.card = 10 + m := by omega
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change S.card + (A \ I).card ≤ A.card + 2 * m at hWidth
  obtain ⟨huI, hKeep⟩ := TenHighThirteen.retained_low_spokes_of_chain
    hCL hCB hOld hI hChain (by omega)
  rw [hC8] at hKeep
  obtain ⟨_, hContact⟩ := retained_center_contact hAll hI hChain (by omega)
  rw [hB10] at hContact
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  have hMarked := c.marked_spoke_budget hI huOut
  change effective G I + bareContacts G (I \ H) u + shortage ≤
    5 * (I \ H).card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hMarked
  have hD := TenHighThirteen.spoke_sum_add_shortfall (I := I) (s := 9)
    (fun v hv => hSpoke v (mem_inter.mp hv).2)
  change (∑ v ∈ S, spokes G H v) + δ = 9 * S.card at hD
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  change (I \ H).card + S.card = I.card at hPart
  change (H \ I).card + S.card = 11 at hHigh
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  change (∑ v ∈ I \ (I ∩ H), bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hLow := c.low_raw_cap (J := I \ H)
    (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩)
  have hGradeSum := sum_le_sum (s := S) (g := fun _ => 18)
    (fun v hv => hAdded v (mem_inter.mp hv).2)
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hGradeSum
  have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hR13 : I.card = 13 := by
    have hCases : I.card = 10 ∨ I.card = 11 ∨ I.card = 12 ∨ I.card = 13 := by omega
    rcases hCases with h10 | h11 | h12 | h13
    · exfalso
      rw [h10] at hFloor
      change 63 ≤ effective G I at hFloor
      have hRaw := c.retained_raw_budget (s := 12) hAll hI hChain (by omega)
        (fun v hv => hGrade v (mem_inter.mp hv).2)
      change effective G I + (B.card - m - 2) ≤ 5 * (I \ H).card + 12 * S.card at hRaw
      omega
    · rw [h11] at hFloor
      change 74 ≤ effective G I at hFloor
      omega
    · rw [h12] at hFloor
      change 84 ≤ effective G I at hFloor
      omega
    · exact h13
  rw [hR13] at hFloor
  change 95 ≤ effective G I at hFloor
  have hSupply (v : Fin 67) (hv : v ∈ S) : bareContacts G H v ≤ 2 * (9 - spokes G H v) := by
    have hPoint := TenHighThirteen.bare_grade_spoke_partition (G := G) (H := H) v
    change bareDegree G v = spokes G H v + bareContacts G H v at hPoint
    have hBound := hAdded v (mem_inter.mp hv).2
    omega
  have hSum : (∑ v ∈ S, bareContacts G H v) ≤ 2 * δ := by
    have h := sum_le_sum hSupply
    simpa only [← mul_sum] using h
  have hDemand := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S U
  change (∑ v ∈ U, bareContacts G S v) + shortage = 2 * U.card + _ at hDemand
  have hErase := sum_erase_add (H \ I) (fun v => bareContacts G S v) huOut
  change (∑ v ∈ U, bareContacts G S v) + bareContacts G S u = _ at hErase
  have hCross : (∑ v ∈ U, bareContacts G S v) + bareContacts G S u ≤
      ∑ v ∈ S, bareContacts G H v := by
    rw [hErase, sum_bareContacts_comm (G := G) S H]
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
  have hUSize : U.card + S.card = 10 := by
    have h := card_erase_of_mem huOut
    change U.card = (H \ I).card - 1 at h
    have hPos := card_pos.mpr ⟨u, huOut⟩
    omega
  have hS8 : S.card = 8 := by omega
  have hRetHigh : A ⊆ I := by
    have hZero : (A \ I).card = 0 := by omega
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hZero)
  have hCenter2 : 2 ≤ bareContacts G S u := by
    have hSub : A ⊆ S.filter (Bare G u) := fun v hv =>
      mem_filter.mpr ⟨mem_inter.mpr ⟨hRetHigh hv, (mem_inter.mp hv).2⟩,
        hAll v (mem_inter.mp hv).1⟩
    have hCount := card_le_card hSub
    change A.card ≤ bareContacts G S u at hCount
    omega
  have hDef3 : δ = 3 := by omega
  have hShortZero : shortage = 0 := by omega
  have hTotalEq : (∑ v ∈ S, bareContacts G H v) = 6 := by omega
  have hTop (v : Fin 67) (hv : v ∈ S) : 8 ≤ spokes G H v := by
    have hPoint := hSupply v hv
    have hRest := sum_le_sum (s := S.erase v)
      (fun w hw => hSupply w (mem_of_mem_erase hw))
    rw [← mul_sum] at hRest
    have hDRemove := sum_erase_add S (fun w => 9 - spokes G H w) hv
    change (∑ w ∈ S.erase v, (9 - spokes G H w)) + _ = δ at hDRemove
    have hHRemove := sum_erase_add S (fun w => bareContacts G H w) hv
    rw [hTotalEq] at hHRemove
    have hSpokeV := hSpoke v (mem_inter.mp hv).2
    have hSplit := TenHighThirteen.bare_grade_spoke_partition (G := G) (H := H) v
    change bareDegree G v = spokes G H v + bareContacts G H v at hSplit
    exact hEqType v (mem_inter.mp hv).2 (by omega)
  let N := S.filter fun v => spokes G H v = 9
  have hN5 : N.card = 5 := by
    have hAt (v : Fin 67) (hv : v ∈ S) :
        (9 - spokes G H v) + (if spokes G H v = 9 then 1 else 0) = 1 := by
      have hLo := hTop v hv
      have hHi := hSpoke v (mem_inter.mp hv).2
      split <;> omega
    have hCount := sum_congr rfl hAt
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← sum_filter] at hCount
    change δ + N.card = S.card at hCount
    omega
  have hN : H.filter (fun v => spokes G H v = 9) = N := by
    ext v
    simp only [N, S, mem_filter, mem_inter]
    constructor
    · intro ⟨hvH, hv9⟩
      refine ⟨⟨?_, hvH⟩, hv9⟩
      by_contra hvI
      have hvU : v ∈ U := mem_erase.mpr ⟨fun hEq => by subst v; omega, mem_sdiff.mpr ⟨hvH, hvI⟩⟩
      have hOne : 2 - bareContacts G S v ≤ shortage :=
        single_le_sum (s := U) (f := fun w => 2 - bareContacts G S w)
          (fun _ _ => Nat.zero_le _) hvU
      have hBound := TenHighThirteen.bareContacts_mono_of_subset
        (G := G) (S := S) (T := H) inter_subset_right v
      have hSplit := TenHighThirteen.bare_grade_spoke_partition (G := G) (H := H) v
      change bareDegree G v = spokes G H v + bareContacts G H v at hSplit
      have hTotal := hAdded v hvH
      omega
    · exact fun ⟨⟨_, hv⟩, h⟩ => ⟨hv, h⟩
  rw [hN, hN5]

#print axioms Context.thirteen_grade_ten_eight_spokes_forces_five_nine_spokes

end

end Erdos151.Order67.ElevenHighThirteen
