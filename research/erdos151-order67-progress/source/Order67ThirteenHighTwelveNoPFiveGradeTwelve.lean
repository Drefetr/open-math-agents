import Order67ThirteenHighTwelveNoPLargeGradeCaps

/-! Five marked highs exclude a degree-twelve high by enlarging a marked cone. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (effective lows spokes)
open ManyHigh (bareRow spokeDeficit)
open TwelveHighUpper (bare_row_card bare_row_independent eightTenHighs omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_no_p_five_excludes_grade_twelve
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hFive : (H.filter fun x => spokes G H x = 8).card = 5)
    (hv : v ∈ H) (hv12 : bareDegree G v = 12) : False := by
  let U := H.filter fun x => spokes G H x = 8
  let A := bareRow G v
  have hU : U ⊆ H := filter_subset _ _
  have hU5 : U.card = 5 := hFive
  have hc4 := rank_twelve_no_p_degree_twelve_spokes_le_four ctx hH hAlpha hP hv hv12
  have hA12 : A.card = 12 := (bare_row_card v).trans hv12
  have hA : G.IsIndepSet A := bare_row_independent v
  have hvA : v ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hvU : v ∉ U := fun h => by have := (mem_filter.mp h).2; omega
  have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) v).1
  change (A ∩ H).card + spokes G H v = bareDegree G v at hCut
  have hHit : ∃ u ∈ U, Bare G v u := by
    by_contra! hn
    have hSub : A ∩ H ⊆ (H \ U).erase v := by
      intro u hu
      obtain ⟨huA,huH⟩ := mem_inter.mp hu
      exact mem_erase.mpr ⟨fun h => hvA (h ▸ huA),
        mem_sdiff.mpr ⟨huH,fun huU => hn u huU (mem_filter.mp huA).2⟩⟩
    have hs := card_le_card hSub
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hv,hvU⟩),card_sdiff_of_subset hU,hH,hU5] at hs
    omega
  obtain ⟨u,huU,hvu⟩ := hHit
  obtain ⟨hu,hu8⟩ := mem_filter.mp huU
  have huv := RankTwelveCrossing.flipBare hvu
  let C := (lows H).filter (Bare G u)
  let K := insert v C
  have hC8 : C.card = 8 := hu8
  have hCL (x : Fin 67) (hx : x ∈ C) : x ∉ H := (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hvC : v ∉ C := fun h => hCL v h hv
  have hK9 : K.card = 9 := by rw [show K = insert v C from rfl,card_insert_of_notMem hvC,hC8]
  have hKH : K ∩ H = {v} := by
    ext x
    simp only [K,mem_inter,mem_insert,mem_singleton]
    exact ⟨fun h => h.1.resolve_right (fun hx => hCL x hx h.2),fun h => ⟨Or.inl h,h.symm ▸ hv⟩⟩
  have hK : G.IsIndepSet K := indep_insert_of_misses (bareNeighbors_independent G (lows H) u)
    (fun l hl hvl => huv.2 ⟨l,(mem_filter.mp hl).2.1.symm,hvl.symm⟩)
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hK
  obtain ⟨hSize,hLost,_⟩ := enlargement_chain_bounds hChain
  rw [hK9] at hSize
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  let S := J ∩ H
  let k := (J ∩ U).card
  let r := bareContacts G (J \ H) u
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let B := ∑ x ∈ J, bareDegree G x
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hKH,card_singleton] at hWidth
  change S.card + ({v} \ J).card ≤ 1 + 2 * m at hWidth
  have hPart := card_sdiff_add_card_inter C J
  have hSub' : C ∩ J ⊆ (J \ H).filter (Bare G u) := fun x hx =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hx).2,hCL x (mem_inter.mp hx).1⟩,
      (mem_filter.mp (mem_inter.mp hx).1).2⟩
  have hLe : (C ∩ J).card ≤ r := card_le_card hSub'
  have hRet : 8 ≤ r + m := by
    have hLose := (card_le_card (sdiff_subset_sdiff_left J (subset_insert v C))).trans hLost
    omega
  have hDrop (h : v ∉ J) : 9 ≤ r + m := by
    have hSub : insert v (C \ J) ⊆ K \ J := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_sdiff.mpr ⟨mem_insert_self _ _,h⟩
      · exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    have hLose := (card_le_card hSub).trans hLost
    rw [card_insert_of_notMem (fun h => hvC (mem_sdiff.mp h).1)] at hLose
    omega
  have hLostHigh (h : v ∉ J) : ({v} \ J : Finset (Fin 67)).card = 1 := by
    have he : ({v} \ J : Finset (Fin 67)) = {v} := by
      ext x
      exact ⟨fun hx => (mem_sdiff.mp hx).1,fun hx =>
        mem_sdiff.mpr ⟨hx,(mem_singleton.mp hx).symm ▸ h⟩⟩
    rw [he,card_singleton]
  have huJ := omitted_of_positive_low_contacts hJ (show 0 < bareContacts G (J \ H) u by omega)
  have hk : k ≤ 4 := by
    have hs : J ∩ U ⊆ U.erase u := fun x hx =>
      mem_erase.mpr ⟨fun h => huJ (h ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    have hb := card_le_card hs
    rw [card_erase_of_mem huU,hU5] at hb
    exact hb
  have hkS : k ≤ S.card := card_le_card (inter_subset_inter_left hU)
  have hSoft : B + k ≤ 5 * J.card + 5 * S.card + δ := by
    have hD := spoke_deficit_eight_count (I := J) ctx.spokesCap
    change spokeDeficit G H J + k = S.card + δ at hD
    have hB := rank_twelve_no_eight_ten_raw_cap (I := J) ctx hH hAlpha hP
    change B ≤ 5 * J.card + 4 * S.card + spokeDeficit G H J at hB
    omega
  have hCoarse : B ≤ 5 * J.card + 7 * S.card := by
    have hb := independent_bare_sum_high_low_cap ctx.lowGrade (I := J) (r := 12)
      (fun x _ => (bare_degree_le_independence_number G x).trans_eq hAlpha)
    have hPart := card_sdiff_add_card_inter J H
    change (J \ H).card + S.card = J.card at hPart
    change B ≤ 5 * (J \ H).card + 12 * S.card at hb
    omega
  have hHard : B + 3 * k ≤ 5 * J.card + 7 * S.card := by
    have hEach (x : Fin 67) (hx : x ∈ S) :
        bareDegree G x + (if x ∈ U then 3 else 0) ≤ 12 := by
      by_cases hxU : x ∈ U
      · obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
        have h := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hxH
        simp [hxU,hx8] at h ⊢ <;> omega
      · simpa [hxU] using (bare_degree_le_independence_number G x).trans_eq hAlpha
    have hSum := sum_le_sum hEach
    have he : S.filter (fun x => x ∈ U) = J ∩ U := by
      ext x
      simp only [S,mem_filter,mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hU h.2⟩,h.2⟩⟩
    rw [sum_add_distrib,← sum_filter,he,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hSum
    have hb := ctx.raw_partition_bound J
    have hPart := card_sdiff_add_card_inter J H
    change (J \ H).card + S.card = J.card at hPart
    change B ≤ 5 * (J \ H).card + ∑ x ∈ S, bareDegree G x at hb
    change (∑ x ∈ S, bareDegree G x) + k * 3 ≤ S.card * 12 at hSum
    omega
  have hMarked {f : ℕ} (hf : f ≤ effective G J) : f + 5 + r + δ ≤ 5 * J.card + 27 + 2 * k := by
    have hb := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hJ hu huJ hf
    change f + U.card + r + δ + _ + _ ≤ 5 * J.card + 26 +
      (if spokes G H u = 8 then 1 else 0) + 2 * k at hb
    rw [hU5,if_pos hu8] at hb
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change B = effective G J + _ at hRaw
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,huJ⟩)
  have hCross := bareContacts_partition (G := G) (I := J) (H := H) u
  change r + bareContacts G S u = bareContacts G J u at hCross
  have hKeep (h : v ∈ J) : 1 ≤ bareContacts G S u :=
    card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_inter.mpr ⟨h,hv⟩,huv⟩⟩
  have hVDef (h : v ∈ J) : 3 ≤ δ := by
    have hd := single_le_sum (s := S) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _)
      (mem_inter.mpr ⟨h,hv⟩)
    change _ ≤ δ at hd
    omega
  rcases (show J.card = 9 ∨ J.card = 10 ∨ J.card = 11 ∨ J.card = 12 by omega) with hn | hn | hn | hn
  · have hf : 52 ≤ effective G J := effective_floor_at_local_nine ctx.fourFree ctx.no14 hJ hLocal hn
    omega
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten ctx.fourFree ctx.no14 hJ hLocal hn
    have hb := hMarked hf
    by_cases hvJ : v ∈ J
    · have he := hKeep hvJ
      have hd := hVDef hvJ
      omega
    · rw [hLostHigh hvJ] at hWidth
      omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal hn
    have hb := hMarked hf
    have ht5 : S.card = 5 := by omega
    have hvJ : v ∈ J := by
      by_contra hh
      rw [hLostHigh hh] at hWidth
      omega
    have hd := hVDef hvJ
    have hSSub : S ⊆ H \ A := fun x hx => mem_sdiff.mpr ⟨(mem_inter.mp hx).2,fun hxA =>
      let hxBare := (mem_filter.mp hxA).2
      hJ hvJ (mem_inter.mp hx).1 hxBare.1.ne hxBare.1⟩
    have hSLe := card_le_card hSSub
    have hHPart := card_sdiff_add_card_inter H A
    rw [inter_comm H A,hH] at hHPart
    have hv4 : spokes G H v = 4 := by omega
    have hvContact : bareContacts G (A \ H) v = 4 := by
      have hPart := card_sdiff_add_card_inter A H
      have he : (A \ H).filter (Bare G v) = A \ H :=
        filter_eq_self.mpr (fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2)
      change ((A \ H).filter (Bare G v)).card = 4
      rw [he]
      omega
    have hALocal := ordinary_local_of_maximum_independent hA (hA12.trans hAlpha.symm)
    have hAFloor := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hA hALocal hA12
    have hABudget := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hA hv hvA hAFloor
    change 84 + U.card + bareContacts G (A \ H) v + _ + _ + _ ≤
      5 * A.card + 26 + (if spokes G H v = 8 then 1 else 0) + 2 * (A ∩ U).card at hABudget
    rw [hU5,hvContact,hA12,if_neg (by omega : spokes G H v ≠ 8)] at hABudget
    have hDis : Disjoint (A ∩ U) (J ∩ U) := Finset.disjoint_left.mpr fun x hx hy =>
      let hxBare := (mem_filter.mp (mem_inter.mp hx).1).2
      hJ hvJ (mem_inter.mp hy).1 hxBare.1.ne hxBare.1
    have hh := card_le_card (show (A ∩ U) ∪ (J ∩ U) ⊆ U from union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint hDis,hU5] at hh
    change (A ∩ U).card + k ≤ 5 at hh
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal hn
    have hb := hMarked hf
    by_cases hvJ : v ∈ J
    · have hd := hVDef hvJ
      omega
    · have he := hDrop hvJ
      rw [hLostHigh hvJ] at hWidth
      omega

#print axioms rank_twelve_no_p_five_excludes_grade_twelve
end Erdos151.Order67
