import Order67ElevenHighThirteenReroot

/-! Eliminate bare low nine-sets at an eleven-high, rank-thirteen terminal. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.thirteen_spokes_eight_from_grade_bounds (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpoke : ∀ v ∈ H, spokes G H v ≤ 9)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 12)
    (hAdded : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 18)
    (hEqType : ∀ v ∈ H, bareDegree G v + spokes G H v = 18 → 8 ≤ spokes G H v)
    {u : Fin 67} (hu : u ∈ H) : spokes G H u ≤ 8 := by
  by_contra! hLarge
  have hu9 : spokes G H u = 9 := by have := hSpoke u hu; omega
  let C := (lows H).filter (Bare G u)
  have hC9 : C.card = 9 := hu9
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hCL : C ⊆ lows H := filter_subset _ _
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hC
  let S := I ∩ H
  let U := (H \ I).erase u
  let N := H.filter fun v => spokes G H v = 9
  let δ := ∑ v ∈ S, (9 - spokes G H v)
  let shortage := ∑ v ∈ U, (2 - bareContacts G S v)
  have hBounds := enlargement_chain_bounds hChain
  have hMax := hI.card_le_indepNum
  have hSize : I.card = 9 + m := by omega
  have hWidth := low_chain_high_bound hCL hChain
  change S.card ≤ 2 * m at hWidth
  obtain ⟨huI, hKeep⟩ := TenHighThirteen.retained_low_spokes_of_chain
    hCL (Subset.refl C) hOld hI hChain (by omega)
  rw [hC9] at hKeep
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
  have hUSize : U.card + S.card = 10 := by
    have hErase := card_erase_of_mem huOut
    change U.card = (H \ I).card - 1 at hErase
    have hPos := card_pos.mpr ⟨u, huOut⟩
    omega
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  change (∑ v ∈ I \ (I ∩ H), bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hLow := c.low_raw_cap (J := I \ H)
    (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hContact := bareContacts_partition (I := I) (H := H) (G := G) u
  have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  have hGradeSum := sum_le_sum (s := S) (g := fun _ => 18)
    (fun v hv => hAdded v (mem_inter.mp hv).2)
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hGradeSum
  have hZeroNine (v : Fin 67) (hv : v ∈ H) (hv9 : spokes G H v = 9) :
      bareContacts G H v = 0 := by
    have hSplit := TenHighThirteen.bare_grade_spoke_partition (G := G) (H := H) v
    change bareDegree G v = spokes G H v + bareContacts G H v at hSplit
    have := hAdded v hv
    omega
  have hDemand := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S U
  change (∑ v ∈ U, bareContacts G S v) + shortage = 2 * U.card + _ at hDemand
  have hCross : (∑ v ∈ U, bareContacts G S v) ≤ ∑ v ∈ S, bareContacts G H v := by
    rw [sum_bareContacts_comm (G := G) U S]
    apply sum_le_sum
    intro v _
    exact TenHighThirteen.bareContacts_mono_of_subset
      (fun w hw => (mem_sdiff.mp (mem_of_mem_erase hw)).1) v
  have hSupply := sum_le_sum (s := S) (f := fun v => bareContacts G H v)
    (g := fun v => 2 * (9 - spokes G H v)) fun v hv => by
      have hPartition := TenHighThirteen.bare_grade_spoke_partition (G := G) (H := H) v
      change bareDegree G v = spokes G H v + bareContacts G H v at hPartition
      have := hAdded v (mem_inter.mp hv).2
      omega
  rw [← mul_sum] at hSupply
  change (∑ v ∈ S, bareContacts G H v) ≤ 2 * δ at hSupply
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · have hI9 : I.card = 9 := by omega
    rw [hI9] at hFloor
    change 52 ≤ effective G I at hFloor
    omega
  · have hI10 : I.card = 10 := by omega
    rw [hI10] at hFloor
    change 63 ≤ effective G I at hFloor
    have hR := c.retained_raw_budget (s := 12) hOld hI hChain (by omega)
      (fun v hv => hGrade v (mem_inter.mp hv).2)
    change effective G I + (C.card - 1 - 2) ≤ 5 * (I \ H).card + 12 * S.card at hR
    omega
  · have hI11 : I.card = 11 := by omega
    rw [hI11] at hFloor
    change 74 ≤ effective G I at hFloor
    omega
  · have hI12 : I.card = 12 := by omega
    rw [hI12] at hFloor
    change 84 ≤ effective G I at hFloor
    have hS6 : S.card = 6 := by omega
    have hDef4 : δ = 4 := by omega
    have hShortZero : shortage = 0 := by omega
    have hEq : (∑ v ∈ S, (bareDegree G v + spokes G H v)) = 108 := by
      rw [sum_add_distrib]
      omega
    have hExact (v : Fin 67) (hv : v ∈ S) : bareDegree G v + spokes G H v = 18 := by
      have hSum := sum_le_sum (s := S.erase v) (g := fun _ => 18)
        (fun w hw => hAdded w (mem_inter.mp (mem_of_mem_erase hw)).2)
      rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hS6] at hSum
      have hRemove := sum_erase_add S (fun w => bareDegree G w + spokes G H w) hv
      rw [hEq] at hRemove
      have hCap := hAdded v (mem_inter.mp hv).2
      omega
    let A := S.filter fun v => spokes G H v = 9
    have hA2 : A.card = 2 := by
      have hAt (v : Fin 67) (hv : v ∈ S) :
          (9 - spokes G H v) + (if spokes G H v = 9 then 1 else 0) = 1 := by
        have hType := hEqType v (mem_inter.mp hv).2 (hExact v hv)
        have hHi := hSpoke v (mem_inter.mp hv).2
        split <;> omega
      have hCount := sum_congr rfl hAt
      simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← sum_filter] at hCount
      change δ + A.card = S.card at hCount
      omega
    have huA : u ∉ A := fun h => huI (mem_inter.mp (mem_filter.mp h).1).1
    have hTotalN : N = insert u A := by
      ext v
      constructor
      · intro hv
        obtain ⟨hvH, hv9⟩ := mem_filter.mp hv
        by_cases hEq : v = u
        · exact mem_insert.mpr (Or.inl hEq)
        · have hvI : v ∈ I := by
            by_contra hvI
            have hvU : v ∈ U := mem_erase.mpr ⟨hEq, mem_sdiff.mpr ⟨hvH, hvI⟩⟩
            have hOne : 2 - bareContacts G S v ≤ shortage :=
              single_le_sum (s := U) (f := fun w => 2 - bareContacts G S w)
                (fun _ _ => Nat.zero_le _) hvU
            have hCap := TenHighThirteen.bareContacts_mono_of_subset
              (G := G) (S := S) (T := H) inter_subset_right v
            have := hZeroNine v hvH hv9
            omega
          exact mem_insert_of_mem (mem_filter.mpr ⟨mem_inter.mpr ⟨hvI, hvH⟩, hv9⟩)
      · intro hv
        rcases mem_insert.mp hv with rfl | hv
        · exact mem_filter.mpr ⟨hu, hu9⟩
        · exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hv).1).2, (mem_filter.mp hv).2⟩
    have hN3 : N.card = 3 := by rw [hTotalN, card_insert_of_notMem huA, hA2]
    have hExists : ∃ v ∈ S, v ∉ A := by
      by_contra! hNo
      have hSizeA := card_le_card (show S ⊆ A from hNo)
      omega
    obtain ⟨v, hv, hvA⟩ := hExists
    have hvH := (mem_inter.mp hv).2
    have hv8 : spokes G H v = 8 := by
      have hLo := hEqType v hvH (hExact v hv)
      have hHi := hSpoke v hvH
      by_contra! hNot
      exact hvA (mem_filter.mpr ⟨hv, by omega⟩)
    have hv10 : bareDegree G v = 10 := by have := hExact v hv; omega
    have hN5 := c.thirteen_grade_ten_eight_spokes_forces_five_nine_spokes
      hAlpha hSpoke hGrade hAdded hEqType hvH hv8 hv10
    change N.card = 5 at hN5
    omega
  · have hI13 : I.card = 13 := by omega
    rw [hI13] at hFloor
    change 95 ≤ effective G I at hFloor
    have hS8 : S.card = 8 := by omega
    have hU2 : U.card = 2 := by omega
    have hDef : δ + shortage ≤ 3 := by omega
    let A := S.filter fun v => spokes G H v = 9
    have hA5 : 5 ≤ A.card := by
      have hAt (v : Fin 67) (hv : v ∈ S) :
          1 ≤ (9 - spokes G H v) + (if spokes G H v = 9 then 1 else 0) := by
        have hUpper := hSpoke v (mem_inter.mp hv).2
        split <;> omega
      have hCount := sum_le_sum hAt
      simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← sum_filter] at hCount
      change S.card ≤ δ + A.card at hCount
      omega
    have huA : u ∉ A := fun h => huI (mem_inter.mp (mem_filter.mp h).1).1
    have hSub : insert u A ⊆ N := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_filter.mpr ⟨hu, hu9⟩
      · exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hv).1).2, (mem_filter.mp hv).2⟩
    have hN6 := card_le_card hSub
    rw [card_insert_of_notMem huA] at hN6
    have hNo (v : Fin 67) (hv : v ∈ H) (hv8 : spokes G H v = 8) :
        bareDegree G v ≠ 10 := by
      intro hv10
      have hN5 := c.thirteen_grade_ten_eight_spokes_forces_five_nine_spokes
        hAlpha hSpoke hGrade hAdded hEqType hv hv8 hv10
      change N.card = 5 at hN5
      omega
    have hAt (v : Fin 67) (hv : v ∈ S) :
        bareContacts G U v ≤ 9 - spokes G H v := by
      have hvH := (mem_inter.mp hv).2
      have hHi := hSpoke v hvH
      have hToH := TenHighThirteen.bareContacts_mono_of_subset (G := G)
        (show U ⊆ H from fun w hw => (mem_sdiff.mp (mem_of_mem_erase hw)).1) v
      by_cases hv9 : spokes G H v = 9
      · have := hZeroNine v hvH hv9
        omega
      by_cases hv8 : spokes G H v = 8
      · have hPart := TenHighThirteen.bare_grade_spoke_partition (G := G) (H := H) v
        change bareDegree G v = spokes G H v + bareContacts G H v at hPart
        have hGradeV := hAdded v hvH
        have hNot := hNo v hvH hv8
        omega
      have hToU : bareContacts G U v ≤ U.card := card_le_card (filter_subset _ _)
      omega
    have hTight : (∑ v ∈ U, bareContacts G S v) ≤ δ := by
      rw [sum_bareContacts_comm (G := G) U S]
      exact sum_le_sum hAt
    omega

#print axioms Context.thirteen_spokes_eight_from_grade_bounds

end

end Erdos151.Order67.ElevenHighThirteen
