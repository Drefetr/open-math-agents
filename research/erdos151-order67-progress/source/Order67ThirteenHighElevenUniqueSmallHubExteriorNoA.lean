import Order67ThirteenHighElevenUniqueSmallHubExteriorNoTen
/-! Independent exterior triples contain no nine-seven high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_unique_small_hub_independent_exterior_no_A
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p = 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hWind : G.IsIndepSet (H \ insert p (H.filter (Bare G p)) : Finset (Fin 67)))
    (hqW : q ∈ H \ insert p (H.filter (Bare G p)))
    (hq9 : bareDegree G q = 9) (hq7 : spokes G H q = 7) : False := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let A := bareRow G q
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hqH := (mem_sdiff.mp hqW).1
  have hqp : q ≠ p := fun he => (mem_sdiff.mp hqW).2 (he ▸ mem_insert_self _ _)
  have hAll9 : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 9 := by
    intro x hxH hxp
    have hh := hUnique x hxH hxp
    have hn : bareDegree G x ≠ 10 := by
      intro hx10
      by_cases hxS : x ∈ S
      · exact rank_eleven_unique_small_hub_no_old_ten c hH hAlpha hpH hp11 (by omega) hUnique hxS hx10
      · have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
        exact rank_eleven_unique_small_hub_independent_exterior_no_ten
          c hH hAlpha hpH hp11 hp2 hUnique hWind hxW hx10
    omega
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card q).trans hq9
  have hA2 : (A ∩ H).card = 2 := by
    have hh := (bare_row_cut (G := G) (H := H) q).1
    change (A ∩ H).card + spokes G H q = bareDegree G q at hh
    omega
  have hANeighbor : A ∩ H ⊆ S := by
    have h := (rank_eleven_unique_small_hub_independent_exterior_contacts
      c hH hAlpha hpH hp11 hp2 hUnique hWind hqW).1
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hxBare := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxD := h (mem_filter.mpr ⟨hxH,hxBare⟩)
    exact (mem_filter.mp hxD).1
  have hAind : G.IsIndepSet A := TwelveHighUpper.bare_row_independent q
  obtain ⟨J,hJ,hStep⟩ := rank_eleven_unique_grade_eleven_nine_seven_has_step c hp11 hq9 hq7 hUnique
  have hJ10 : J.card = 10 := hStep.size.trans (by rw [hA9])
  have hChain : EnlargementChain A J 1 := .step hStep.size hStep.lost (.refl J)
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change (J ∩ H).card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 at hWidth
  have hLostHigh : ((A ∩ H) \ J).card ≤ 1 :=
    (card_le_card (sdiff_subset_sdiff_left J inter_subset_left)).trans hStep.lost
  have hPartHigh := card_sdiff_add_card_inter (A ∩ H) J
  have hOldRetain : 1 ≤ ((A ∩ H) ∩ J).card := by omega
  have hpJ : p ∉ J := by
    intro hpJ
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < ((A ∩ H) ∩ J).card)
    have hxS := hANeighbor (mem_inter.mp hx).1
    have hpx := (mem_filter.mp hxS).2
    exact hJ hpJ (mem_inter.mp hx).2 hpx.1.ne hpx.1
  have hRawCap (B : Finset (Fin 67)) (hpB : p ∉ B) :
      (∑ x ∈ B, bareDegree G x) ≤ 5 * B.card + 4 * (B ∩ H).card := by
    have hHi : (∑ x ∈ B ∩ H, bareDegree G x) ≤ 9 * (B ∩ H).card := by
      have h := sum_le_sum (s := B ∩ H) (f := bareDegree G) (g := fun _ => 9) (by
        intro x hx
        obtain ⟨hxB,hxH⟩ := mem_inter.mp hx
        exact hAll9 x hxH (fun he => hpB (he ▸ hxB)))
      simpa [Nat.mul_comm] using h
    have hLo : (∑ x ∈ B \ H, bareDegree G x) ≤ 5 * (B \ H).card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := B \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : B ∩ H ⊆ B)
    rw [sdiff_inter_self_left] at hSplit
    have hPart := card_sdiff_add_card_inter B H
    omega
  have hNonlocal : ¬ OrdinaryLocal G J := by
    intro hLocal
    have hEff : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLocal hJ10
    have hLost : (A \ J).card ≤ 1 := hStep.lost
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ J.filter (Bare G q) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
    have hc := card_le_card hSub
    change _ ≤ bareContacts G J q at hc
    have hqJ : q ∉ J := by
      intro hqJ
      have hp : 0 < (J.filter (Bare G q)).card := by change 0 < bareContacts G J q; omega
      obtain ⟨x,hx⟩ := card_pos.mp hp
      have hb := (mem_filter.mp hx).2
      exact hJ hqJ (mem_filter.mp hx).1 hb.1.ne hb.1
    have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hqJ⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ x ∈ J, bareDegree G x) = effective G J +
      ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
    have hCap := hRawCap J hpJ
    omega
  obtain ⟨K,hK,hNext⟩ := exists_ordinary_enlargement_step hJ hNonlocal
  have hChain2 : EnlargementChain A K 2 := .step hStep.size hStep.lost (.step hNext.size hNext.lost (.refl K))
  obtain ⟨hK11,hK6,hKeep,hDef,hRawLo⟩ :=
    rank_eleven_zero_nine_seven_two_step_profile c hH hAlpha hZero hqH hq9 hq7 hK hChain2
  have hpK : p ∉ K := by
    intro hpK
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A ∩ H).card by omega)
    have hxS := hANeighbor hx
    have hpx := (mem_filter.mp hxS).2
    have hxK := hKeep hx
    exact hK hpK hxK hpx.1.ne hpx.1
  have hCap := hRawCap K hpK
  have hHighCap : (∑ x ∈ K ∩ H, bareDegree G x) ≤ 9 * (K ∩ H).card := by
    have hh := sum_le_sum (s := K ∩ H) (f := bareDegree G) (g := fun _ => 9) (by
      intro x hx
      obtain ⟨hxK,hxH⟩ := mem_inter.mp hx
      exact hAll9 x hxH (fun he => hpK (he ▸ hxK)))
    simpa [Nat.mul_comm] using hh
  have hLowCap : (∑ x ∈ K \ H, bareDegree G x) ≤ 5 * (K \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := K \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : K ∩ H ⊆ K)
  rw [sdiff_inter_self_left] at hSplit
  have hPart := card_sdiff_add_card_inter K H
  have hLow5 : (K \ H).card = 5 := by omega
  have hAllGrade : ∀ x ∈ K ∩ H, bareDegree G x = 9 := by
    have hEq : (∑ x ∈ K ∩ H, bareDegree G x) = ∑ _x ∈ K ∩ H, (9 : ℕ) := by
      rw [sum_const,smul_eq_mul]
      omega
    have hPoint : ∀ x ∈ K ∩ H, bareDegree G x ≤ 9 := by
      intro x hx
      exact hAll9 x (mem_inter.mp hx).2 (fun he => hpK (he ▸ (mem_inter.mp hx).1))
    exact (sum_eq_sum_iff_of_le hPoint).mp hEq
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
  have hqK : q ∉ K := by
    intro hqK
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A ∩ H).card by omega)
    have hb := (mem_filter.mp (mem_inter.mp hx).1).2
    exact hK hqK (hKeep hx) hb.1.ne hb.1
  have hWBound : (K ∩ W).card ≤ 2 := by
    have hsub : K ∩ W ⊆ W.erase q := by
      intro x hx
      exact mem_erase.mpr ⟨fun he => hqK (he ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    have hc := card_le_card hsub
    have hqW' : q ∈ W := hqW
    rw [card_erase_of_mem hqW',hW3] at hc
    omega
  have hCover : K ∩ H ⊆ (K ∩ S) ∪ (K ∩ W) := by
    intro x hx
    obtain ⟨hxK,hxH⟩ := mem_inter.mp hx
    by_cases hxS : x ∈ S
    · exact mem_union_left _ (mem_inter.mpr ⟨hxK,hxS⟩)
    · have hxp : x ≠ p := fun he => hpK (he ▸ hxK)
      have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
      exact mem_union_right _ (mem_inter.mpr ⟨hxK,hxW⟩)
  have hS4 : 4 ≤ (K ∩ S).card := by
    have hh := (card_le_card hCover).trans (card_union_le _ _)
    omega
  have hDefEach : ∀ x ∈ K ∩ S, 1 ≤ 7 - spokes G H x := by
    intro x hx
    have hxK := (mem_inter.mp hx).1
    have hxS := (mem_inter.mp hx).2
    have hxH := (mem_filter.mp hxS).1
    have hb := hAllGrade x (mem_inter.mpr ⟨hxK,hxH⟩)
    have hn : spokes G H x ≠ 7 := fun he =>
      rank_eleven_unique_small_hub_no_old_A c hH hAlpha hpH hp11 (by omega) hUnique hxS hb he
    have hc := c.spokesCap x hxH
    have he8 : spokes G H x ≠ 8 := by
      intro he
      have hp : 0 < (isolates G H).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,he⟩⟩
      omega
    omega
  have hSumLower : (K ∩ S).card ≤ ∑ x ∈ K ∩ S, (7 - spokes G H x) := by
    have hh := sum_le_sum (s := K ∩ S) (f := fun _ => (1 : ℕ)) hDefEach
    simpa using hh
  have hSsub : K ∩ S ⊆ K ∩ H := by
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩
  have hSumSub := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x)
    hSsub (fun _ _ _ => Nat.zero_le _)
  change (∑ x ∈ K ∩ S, (7 - spokes G H x)) ≤ sevenDeficit G H K at hSumSub
  omega
#print axioms rank_eleven_unique_small_hub_independent_exterior_no_A
end Erdos151.Order67
