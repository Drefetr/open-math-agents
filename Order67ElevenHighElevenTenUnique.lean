import Order67ElevenHighThirteenAfterNine
import Order67HighTerminals

/-! A three-spoke cap at grade ten forces grade-ten uniqueness. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.eleven_grade_ten_unique_of_spokes_le_three (c : Context G H)
    (hAlpha : G.indepNum = 11)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGradeSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 15)
    (hTenSpokes : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 3)
    {p q : Fin 67} (hp : p ∈ H) (hq : q ∈ H)
    (hp10 : bareDegree G p = 10) (hq10 : bareDegree G q = 10) : p = q := by
  by_contra hpq
  let P := H.filter (Bare G p)
  let Q := H.filter (Bare G q)
  let T := (H.erase p).erase q
  let A := H.filter fun v => spokes G H v = 7
  have hp3 := hTenSpokes p hp hp10
  have hq3 := hTenSpokes q hq hq10
  have hpSplit := bare_grade_spoke_split (G := G) (H := H) p
  have hqSplit := bare_grade_spoke_split (G := G) (H := H) q
  change bareDegree G p = spokes G H p + P.card at hpSplit
  change bareDegree G q = spokes G H q + Q.card at hqSplit
  have hNoAdj : ¬ G.Adj p q := by
    intro hadj
    have hDisj := disjoint_bare_neighbor_filters_of_adj (U := H) hadj
    change Disjoint P Q at hDisj
    have hUn := card_le_card (union_subset (show P ⊆ H from filter_subset _ _)
      (show Q ⊆ H from filter_subset _ _))
    rw [card_union_of_disjoint hDisj, c.eleven] at hUn
    omega
  have hSymm {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm, fun ⟨z, hzy, hzx⟩ => h.2 ⟨z, hzx, hzy⟩⟩
  have hPT : P ⊆ T := by
    intro v hv
    obtain ⟨hvH, hpv⟩ := mem_filter.mp hv
    exact mem_erase.mpr ⟨fun hvq => hNoAdj (hvq ▸ hpv.1),
      mem_erase.mpr ⟨hpv.1.ne.symm, hvH⟩⟩
  have hQT : Q ⊆ T := by
    intro v hv
    obtain ⟨hvH, hqv⟩ := mem_filter.mp hv
    exact mem_erase.mpr ⟨hqv.1.ne.symm,
      mem_erase.mpr ⟨fun hvp => hNoAdj (hvp ▸ hqv.1.symm), hvH⟩⟩
  have hT9 : T.card = 9 := by
    change ((H.erase p).erase q).card = 9
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hpq, hq⟩),
      card_erase_of_mem hp, c.eleven]
  have hAT : A ⊆ T := by
    intro v hv
    obtain ⟨hvH, hv7⟩ := mem_filter.mp hv
    refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hvH⟩⟩
    · rintro rfl
      omega
    · rintro rfl
      omega
  have hDisjoint : Disjoint (P ∩ Q) A := disjoint_left.mpr fun v hv hvA => by
    obtain ⟨hvH, hv7⟩ := mem_filter.mp hvA
    obtain ⟨hvP, hvQ⟩ := mem_inter.mp hv
    have hPair : ({p, q} : Finset (Fin 67)) ⊆ H.filter (Bare G v) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨hp, hSymm (mem_filter.mp hvP).2⟩
      · rw [mem_singleton.mp hx]
        exact mem_filter.mpr ⟨hq, hSymm (mem_filter.mp hvQ).2⟩
    have hTwo := card_le_card hPair
    rw [card_pair hpq] at hTwo
    change 2 ≤ bareContacts G H v at hTwo
    have hSplit := bare_grade_spoke_split (G := G) (H := H) v
    have hSum := hGradeSum v hvH
    omega
  have hA4 : A.card ≤ 4 := by
    have hUnion := card_le_card (union_subset hPT hQT)
    have hSize := card_union_add_card_inter P Q
    have hAll : ((P ∩ Q) ∪ A).card ≤ T.card :=
      card_le_card (union_subset (inter_subset_left.trans hPT) hAT)
    rw [card_union_of_disjoint hDisjoint] at hAll
    omega
  obtain ⟨I, hImax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hImax.isIndepSet
  have hI11 := hImax.card_eq.trans hAlpha
  have hLocal := ordinary_local_of_maximum_independent hI hImax.card_eq
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  simp [rankFloor, hI11] at hFloor
  let S := I ∩ H
  have hLowGrade (v : Fin 67) (hv : v ∈ I \ H) : bareDegree G v ≤ 5 :=
    c.lowGrade v (mem_sdiff.mp hv).2
  have hMark := effective_sum_add_low_contacts_to_highs_le (H := H) hI hLowGrade
  change effective G I + _ ≤
    5 * (I \ H).card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hMark
  have hLowPart : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  have hHighPart : (H \ I).card + S.card = 11 := c.high_partition I
  have hSpokeSum : 7 * S.card ≤ (∑ v ∈ S, spokes G H v) + 3 := by omega
  have hEach (v : Fin 67) (hv : v ∈ S) :
      spokes G H v ≤ 6 + (if spokes G H v = 7 then 1 else 0) := by
    have := hSpokes v (mem_inter.mp hv).2
    split <;> omega
  have hSelUpper := sum_le_sum (s := S) hEach
  rw [sum_add_distrib, ← sum_filter] at hSelUpper
  have hAcard := card_le_card (show S.filter (fun v => spokes G H v = 7) ⊆ A from
    filter_subset_filter _ inter_subset_right)
  have hS7 : S.card ≤ 7 := by
    simp [Nat.mul_comm] at hSelUpper
    omega
  have hNotSelect (u : Fin 67) (hu : u ∈ H) (hu3 : spokes G H u ≤ 3) : u ∉ I := by
    intro huI
    have huS : u ∈ S := mem_inter.mpr ⟨huI, hu⟩
    have hRest := sum_le_sum (s := S.erase u) (g := fun _ => (7 : Nat)) fun v hv =>
      hSpokes v (mem_inter.mp (mem_of_mem_erase hv)).2
    rw [sum_const, smul_eq_mul, card_erase_of_mem huS] at hRest
    have hErase := sum_erase_add S (fun v => spokes G H v) huS
    have hPos := card_pos.mpr ⟨u, huS⟩
    omega
  have hpI := hNotSelect p hp hp3
  have hqI := hNotSelect q hq hq3
  have hST : S ⊆ T := by
    intro v hv
    obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
    exact mem_erase.mpr ⟨fun hvq => hqI (hvq ▸ hvI),
      mem_erase.mpr ⟨fun hvp => hpI (hvp ▸ hvI), hvH⟩⟩
  have hLoss : (T \ S).card = 9 - S.card := by rw [card_sdiff_of_subset hST, hT9]
  have hRetain (u : Fin 67) (F : Finset (Fin 67)) (hFT : F ⊆ T)
      (hBare : ∀ v ∈ F, Bare G u v) :
      F.card ≤ bareContacts G I u + (9 - S.card) := by
    have hOut := card_le_card (show F \ S ⊆ T \ S from
      fun v hv => mem_sdiff.mpr ⟨hFT (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩)
    have hSub : F ∩ S ⊆ I.filter (Bare G u) := by
      intro v hv
      obtain ⟨hvF, hvS⟩ := mem_inter.mp hv
      exact mem_filter.mpr ⟨(mem_inter.mp hvS).1, hBare v hvF⟩
    have hIn := card_le_card hSub
    change (F ∩ S).card ≤ bareContacts G I u at hIn
    have hPart := card_sdiff_add_card_inter F S
    omega
  have hPkeep := hRetain p P hPT fun v hv => (mem_filter.mp hv).2
  have hQkeep := hRetain q Q hQT fun v hv => (mem_filter.mp hv).2
  have hCross : 2 * S.card ≤ bareContacts G I p + bareContacts G I q + 4 := by omega
  have hPairOut : ({p, q} : Finset (Fin 67)) ⊆ univ \ I := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_sdiff.mpr ⟨mem_univ _, hpI⟩
    · rw [mem_singleton.mp hv]
      exact mem_sdiff.mpr ⟨mem_univ q, hqI⟩
  have hCharge := sum_le_sum_of_subset_of_nonneg (f := fun v => bareContacts G I v - 2)
    hPairOut (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair hpq] at hCharge
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hRawSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [show I \ S = I \ H from sdiff_inter_self_left I H] at hRawSplit
  have hLow := c.low_raw_cap (J := I \ H)
    (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩)
  have hSelected := sum_le_sum (s := S) fun v hv => hGradeSum v (mem_inter.mp hv).2
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hSelected
  omega

#print axioms Context.eleven_grade_ten_unique_of_spokes_le_three

end Erdos151.Order67.ElevenHighThirteen
