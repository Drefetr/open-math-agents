import Order67ThirteenHighElevenUniqueSmallHubTwoSpokeRHitsRow
/-! A ten-five exterior high cannot also hit the third exterior high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_eleven_unique_small_hub_two_spoke_no_R_hits_third
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q y z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p = 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hqW : q ∈ H \ insert p (H.filter (Bare G p)))
    (hyW : y ∈ H \ insert p (H.filter (Bare G p)))
    (hzW : z ∈ H \ insert p (H.filter (Bare G p)))
    (hqy : q ≠ y) (hqz : q ≠ z) (hyz : y ≠ z) (hNotAdj : ¬ G.Adj q y)
    (hq10 : bareDegree G q = 10) (hq5 : spokes G H q = 5)
    (hqzBare : Bare G q z) (hyzBare : Bare G y z) : False := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let A := bareRow G q
  let X := S.filter (Bare G q)
  have hqH := (mem_sdiff.mp hqW).1
  have hzH := (mem_sdiff.mp hzW).1
  have hqp : q ≠ p := fun he => (mem_sdiff.mp hqW).2 (he ▸ mem_insert_self _ _)
  have hzS : z ∉ S := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
  have hNotP : ¬ Bare G q p := by
    intro h
    exact (mem_sdiff.mp hqW).2 (mem_insert_of_mem (mem_filter.mpr ⟨hqH,flipBare h⟩))
  obtain ⟨hX4,hRow,hz9⟩ := rank_eleven_unique_small_hub_two_spoke_R_hits_third_old_row
    c hH hAlpha hpH hp11 hp2 hUnique hqW hyW hzW hqy hqz hyz hNotAdj hq10 hq5 hqzBare
  change X.card = 4 at hX4
  change H.filter (Bare G q) = insert z X at hRow
  have hW3 : W.card = 3 := by
    have hS : S.card + spokes G H p = 11 := by
      obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
      rw [hr] at h
      change S.card + spokes G H p = bareDegree G p at h
      omega
    have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
    have hPart : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
    dsimp [W]
    rw [card_sdiff_of_subset hPart,card_insert_of_notMem hpS]
    omega
  have hWset : W = {q,y,z} := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · simp [hqy,hqz,hyz,hW3]
  have hOld9 : ∀ x ∈ S, bareDegree G x ≤ 9 := by
    intro x hx
    have hxH := (mem_filter.mp hx).1
    have hxp : x ≠ p := (mem_filter.mp hx).2.1.ne.symm
    have hh := hUnique x hxH hxp
    have hn := rank_eleven_unique_small_hub_no_old_ten c hH hAlpha hpH hp11 (by omega) hUnique hx
    omega
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card q).trans hq10
  have hAH5 : (A ∩ H).card = 5 := by
    have hh := (bare_row_cut (G := G) (H := H) q).1
    change (A ∩ H).card + spokes G H q = bareDegree G q at hh
    omega
  have hAind : G.IsIndepSet A := TwelveHighUpper.bare_row_independent q
  have hpA : p ∉ A := fun h => hNotP (mem_filter.mp h).2
  have hqA : q ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hyA : y ∉ A := fun h => hNotAdj (mem_filter.mp h).2.1
  have hzA : z ∈ A := mem_filter.mpr ⟨mem_univ _,hqzBare⟩
  have hXsubA : X ⊆ A := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  have hXsubS : X ⊆ S := filter_subset _ _
  have hAHigh9 : ∀ x ∈ A ∩ H, bareDegree G x ≤ 9 := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hxBare := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxrow : x ∈ insert z X := hRow ▸ (mem_filter.mpr ⟨hxH,hxBare⟩)
    rcases mem_insert.mp hxrow with rfl | hxX
    · exact hz9
    · exact hOld9 x (hXsubS hxX)
  have hNonlocal : ¬ OrdinaryLocal G A := by
    intro hLoc
    have hEff : 63 ≤ effective G A := effective_floor_at_local_ten c.fourFree c.no14 hAind hLoc hA10
    have hQC : bareContacts G A q = 10 := by
      have heq : A.filter (Bare G q) = A := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
      change (A.filter (Bare G q)).card = 10
      rw [heq,hA10]
    have hPC : 4 ≤ bareContacts G A p := by
      have hsub : X ⊆ A.filter (Bare G p) := by
        intro x hx
        exact mem_filter.mpr ⟨hXsubA hx,(mem_filter.mp (hXsubS hx)).2⟩
      have hh := card_le_card hsub
      change X.card ≤ bareContacts G A p at hh
      omega
    have hpq : p ≠ q := Ne.symm hqp
    have hPair : ({p,q} : Finset (Fin 67)) ⊆ univ \ A :=
      insert_subset (mem_sdiff.mpr ⟨mem_univ _,hpA⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,hqA⟩))
    have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G A x - 2)
      hPair (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simpa using hpq),sum_singleton] at hEx
    have hRaw := bareDegree_sum_eq_effective_add_excess hAind
    change (∑ x ∈ A, bareDegree G x) = effective G A +
      ∑ x ∈ univ \ A, (bareContacts G A x - 2) at hRaw
    have hHi : (∑ x ∈ A ∩ H, bareDegree G x) ≤ 9 * (A ∩ H).card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := A ∩ H) hAHigh9
    have hLo : (∑ x ∈ A \ H, bareDegree G x) ≤ 5 * (A \ H).card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := A \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    have hPart := card_sdiff_add_card_inter A H
    have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : A ∩ H ⊆ A)
    rw [sdiff_inter_self_left] at hSplit
    omega
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hAind hNonlocal
  have hJ11 : J.card = 11 := hStep.size.trans (by rw [hA10])
  have hLost : (A \ J).card ≤ 1 := hStep.lost
  have hRet := card_sdiff_add_card_inter A J
  have hSub : A ∩ J ⊆ J.filter (Bare G q) := fun x hx =>
    mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
  have hc := card_le_card hSub
  change _ ≤ bareContacts G J q at hc
  have hQC : 9 ≤ bareContacts G J q := by omega
  have hqJ : q ∉ J := by
    intro hqJ
    have hp : 0 < (J.filter (Bare G q)).card := by change 0 < bareContacts G J q; omega
    obtain ⟨x,hx⟩ := card_pos.mp hp
    have hb := (mem_filter.mp hx).2
    exact hJ hqJ (mem_filter.mp hx).1 hb.1.ne hb.1
  have hLostX := card_le_card (sdiff_subset_sdiff_left J hXsubA)
  have hPartX := card_sdiff_add_card_inter X J
  have hRetX : 3 ≤ (X ∩ J).card := by omega
  have hPC3 : 3 ≤ bareContacts G J p := by
    have hsub : X ∩ J ⊆ J.filter (Bare G p) := by
      intro x hx
      have hxS := hXsubS (mem_inter.mp hx).1
      exact mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp hxS).2⟩
    have hh := card_le_card hsub
    change (X ∩ J).card ≤ bareContacts G J p at hh
    omega
  have hpJ : p ∉ J := by
    intro hpJ
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (X ∩ J).card by omega)
    have hpx := (mem_filter.mp (hXsubS (mem_inter.mp hx).1)).2
    exact hJ hpJ (mem_inter.mp hx).2 hpx.1.ne hpx.1
  have hJHigh : ∀ x ∈ J ∩ H, bareDegree G x ≤ 9 + (if x = y then 1 else 0) := by
    intro x hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
    have hxp : x ≠ p := fun he => hpJ (he ▸ hxJ)
    by_cases hxy : x = y
    · subst x
      simpa using hUnique y hxH hxp
    · simp only [hxy,if_false,add_zero]
      by_cases hxS : x ∈ S
      · exact hOld9 x hxS
      · have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
        rw [hWset] at hxW
        simp only [mem_insert,mem_singleton] at hxW
        rcases hxW with rfl | rfl | rfl
        · exact (hqJ hxJ).elim
        · exact (hxy rfl).elim
        · exact hz9
  have hJHi := sum_le_sum hJHigh
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hJHi
  simp only [sum_ite_eq'] at hJHi
  have hJLo : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := J \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hSplit
  have hPart := card_sdiff_add_card_inter J H
  have hCap : (∑ x ∈ J, bareDegree G x) ≤ 56 + 4 * (J ∩ H).card := by split at hJHi <;> omega
  have hEff : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
  have hpq : p ≠ q := Ne.symm hqp
  have hPair : ({p,q} : Finset (Fin 67)) ⊆ univ \ J :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _,hpJ⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,hqJ⟩))
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G J x - 2)
    hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using hpq),sum_singleton] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hChain : EnlargementChain A J 1 := .step hStep.size hStep.lost (.refl J)
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change (J ∩ H).card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 * 1 at hWidth
  have hSeven : (J ∩ H).card = 7 := by omega
  have hKeep : (A ∩ H) \ J = ∅ := by apply card_eq_zero.mp; omega
  have hzJ : z ∈ J := by
    by_contra hn
    have hm : z ∈ (A ∩ H) \ J := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hzA,hzH⟩,hn⟩
    rw [hKeep] at hm
    exact notMem_empty _ hm
  have hyJ : y ∉ J := fun hyJ => hJ hyJ hzJ hyzBare.1.ne hyzBare.1
  have hTsub : J ∩ H ⊆ (J ∩ S) ∪ {z} := by
    intro x hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
    by_cases hxS : x ∈ S
    · exact mem_union_left _ (mem_inter.mpr ⟨hxJ,hxS⟩)
    · have hxp : x ≠ p := fun he => hpJ (he ▸ hxJ)
      have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
      rw [hWset] at hxW
      simp only [mem_insert,mem_singleton] at hxW
      rcases hxW with rfl | rfl | rfl
      · exact (hqJ hxJ).elim
      · exact (hyJ hxJ).elim
      · exact mem_union_right _ (mem_singleton_self _)
  have hS6 : 6 ≤ (J ∩ S).card := by
    have hh := (card_le_card hTsub).trans (card_union_le _ _)
    simp only [card_singleton] at hh
    omega
  have hP6 : 6 ≤ bareContacts G J p := by
    have hh : J ∩ S ⊆ J.filter (Bare G p) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).2⟩
    have hc := card_le_card hh
    change (J ∩ S).card ≤ bareContacts G J p at hc
    omega
  omega
#print axioms rank_eleven_unique_small_hub_two_spoke_no_R_hits_third
end Erdos151.Order67
