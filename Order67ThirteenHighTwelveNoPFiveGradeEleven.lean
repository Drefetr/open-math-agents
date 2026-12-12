import Order67ThirteenHighTwelveNoPFiveElevenSix
import Order67ThirteenHighTwelveBareRowSuccessor

/-! At five marked highs, a degree-eleven high cannot support a marked bare leaf. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (effective lows spokes)
open ManyHigh (bareRow bare_row_cut spokeDeficit)
open RankTwelveCrossing (flipBare)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
private theorem rank_twelve_no_p_five_eleven_spokes_le_five
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hFive : (H.filter fun x => spokes G H x = 8).card = 5)
    (hv : v ∈ H) (hv11 : bareDegree G v = 11) : spokes G H v ≤ 5 := by
  have hCap := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hv
  have hn6 : spokes G H v ≠ 6 := fun hc =>
    rank_twelve_no_p_five_excludes_eleven_six ctx hH hAlpha hP hFive hv hc hv11
  omega

open Classical in
private theorem rank_twelve_no_p_five_raw_charged_grade_eleven
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hFive : (H.filter fun x => spokes G H x = 8).card = 5) :
    let U := H.filter fun x => spokes G H x = 8
    let B := ∑ x ∈ J, bareDegree G x
    let δ := ∑ x ∈ J ∩ H, (7 - spokes G H x)
    B ≤ 5 * J.card + 6 * (J ∩ H).card ∧
    B + (J ∩ U).card ≤ 5 * J.card + 5 * (J ∩ H).card + δ ∧
    2 * B + 2 * (J ∩ U).card ≤ 10 * J.card + 10 * (J ∩ H).card + δ := by
  intro U B δ
  let S := J ∩ H
  have hGrade (x : Fin 67) (hx : x ∈ H) : bareDegree G x ≤ 11 := by
    have hCap := (bare_degree_le_independence_number G x).trans_eq hAlpha
    have hn : bareDegree G x ≠ 12 := rank_twelve_no_p_five_excludes_grade_twelve ctx hH hAlpha hP hFive hx
    omega
  have hEach (x : Fin 67) (hx : x ∈ S) :
      2 * bareDegree G x + (if x ∈ U then 2 else 0) ≤ 20 + (7 - spokes G H x) := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxU : x ∈ U
    · have hc := (mem_filter.mp hxU).2
      have hb := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hxH
      simp [hxU,hc] at hb ⊢
      omega
    · have hb := hGrade x hxH
      by_cases hx11 : bareDegree G x = 11
      · have hc := rank_twelve_no_p_five_eleven_spokes_le_five ctx hH hAlpha hP hFive hxH hx11
        simp only [if_neg hxU]
        omega
      · simp only [if_neg hxU]
        omega
  have hSum := sum_le_sum hEach
  have hSel : S.filter (fun x => x ∈ U) = J ∩ U := by
    ext x
    simp only [S,U,mem_filter,mem_inter]
    tauto
  rw [sum_add_distrib,← Finset.mul_sum,← sum_filter,hSel,sum_add_distrib,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul] at hSum
  change 2 * (∑ x ∈ S, bareDegree G x) + (J ∩ U).card * 2 ≤ S.card * 20 + δ at hSum
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  have hRaw := ctx.raw_partition_bound J
  change B ≤ 5 * (J \ H).card + (∑ x ∈ S, bareDegree G x) at hRaw
  have hCoarse := sum_le_sum (s := S) (fun x hx => hGrade x (mem_inter.mp hx).2)
  rw [sum_const,smul_eq_mul] at hCoarse
  have hDef := spoke_deficit_eight_count (I := J) ctx.spokesCap
  change spokeDeficit G H J + (J ∩ U).card = S.card + δ at hDef
  have hSoft := rank_twelve_no_eight_ten_raw_cap (I := J) ctx hH hAlpha hP
  change B ≤ 5 * J.card + 4 * S.card + spokeDeficit G H J at hSoft
  change B ≤ 5 * J.card + 6 * S.card ∧ B + (J ∩ U).card ≤ 5 * J.card + 5 * S.card + δ ∧
    2 * B + 2 * (J ∩ U).card ≤ 10 * J.card + 10 * S.card + δ
  exact ⟨by omega,by omega,by omega⟩

open Classical in
theorem rank_twelve_no_p_five_grade_eleven_has_no_marked_bare_neighbour
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hFive : (H.filter fun x => spokes G H x = 8).card = 5)
    (hv : v ∈ H) (hv11 : bareDegree G v = 11) (hu : u ∈ H) (hu8 : spokes G H u = 8) :
    ¬ Bare G v u := by
  intro hvu
  have huv := flipBare hvu
  let U := H.filter fun x => spokes G H x = 8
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
  have hSize := (enlargement_chain_bounds hChain).1
  rw [hK9] at hSize
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  let S := J ∩ H
  let k := (J ∩ U).card
  let r := bareContacts G (J \ H) u
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let B := ∑ x ∈ J, bareDegree G x
  let d := ({v} \ J : Finset (Fin 67)).card
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hKH,card_singleton] at hWidth
  change S.card + d ≤ 1 + 2 * m at hWidth
  have hRetained := enlargement_chain_retains_lows hChain (H := ({v} : Finset (Fin 67)))
    (singleton_subset_iff.mpr (mem_insert_self _ _)) (subset_insert v C)
    (Finset.disjoint_left.mpr (fun x hx hy => hvC ((mem_singleton.mp hx) ▸ hy)))
  have hLe : (C ∩ J).card ≤ r := card_le_card (fun x hx =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hx).2,hCL x (mem_inter.mp hx).1⟩,
      (mem_filter.mp (mem_inter.mp hx).1).2⟩)
  change C.card - (m - d) ≤ (C ∩ J).card at hRetained
  rw [hC8] at hRetained
  have hKeep (hvJ : v ∉ J) : d = 1 := by
    have he : ({v} \ J : Finset (Fin 67)) = {v} := by
      ext x
      simp only [mem_sdiff,mem_singleton]
      exact ⟨And.left,fun h => ⟨h,h.symm ▸ hvJ⟩⟩
    change ({v} \ J : Finset (Fin 67)).card = 1
    rw [he,card_singleton]
  have huJ := omitted_of_positive_low_contacts hJ (show 0 < bareContacts G (J \ H) u by omega)
  have hk : k ≤ 4 := by
    have hs : J ∩ U ⊆ U.erase u := fun x hx =>
      mem_erase.mpr ⟨fun h => huJ (h ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    have hb := card_le_card hs
    rw [card_erase_of_mem (mem_filter.mpr ⟨hu,hu8⟩),show U.card = 5 from hFive] at hb
    exact hb
  have hMarked {f : ℕ} (hf : f ≤ effective G J) : f + 5 + r + δ ≤ 5 * J.card + 27 + 2 * k := by
    have hb := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hJ hu huJ hf
    change f + U.card + r + δ + _ + _ ≤ 5 * J.card + 26 +
      (if spokes G H u = 8 then 1 else 0) + 2 * k at hb
    rw [show U.card = 5 from hFive,if_pos hu8] at hb
    omega
  obtain ⟨hCoarse,hSoft,hCharged⟩ := rank_twelve_no_p_five_raw_charged_grade_eleven
    (J := J) ctx hH hAlpha hP hFive
  change B ≤ 5 * J.card + 6 * S.card at hCoarse
  change B + k ≤ 5 * J.card + 5 * S.card + δ at hSoft
  change 2 * B + 2 * k ≤ 10 * J.card + 10 * S.card + δ at hCharged
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change B = effective G J + _ at hRaw
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,huJ⟩)
  have hCross := bareContacts_partition (G := G) (I := J) (H := H) u
  change r + bareContacts G S u = bareContacts G J u at hCross
  have hHit (hvJ : v ∈ J) : 1 ≤ bareContacts G S u :=
    card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_inter.mpr ⟨hvJ,hv⟩,huv⟩⟩
  have hVDef (hvJ : v ∈ J) : 2 ≤ δ := by
    have hv5 := rank_twelve_no_p_five_eleven_spokes_le_five ctx hH hAlpha hP hFive hv hv11
    have hd := single_le_sum (s := S) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _)
      (mem_inter.mpr ⟨hvJ,hv⟩)
    change _ ≤ δ at hd
    omega
  rcases (show J.card = 9 ∨ J.card = 10 ∨ J.card = 11 ∨ J.card = 12 by omega) with hn | hn | hn | hn
  · have hf : 52 ≤ effective G J := effective_floor_at_local_nine ctx.fourFree ctx.no14 hJ hLocal hn
    omega
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten ctx.fourFree ctx.no14 hJ hLocal hn
    by_cases hvJ : v ∈ J
    · have he := hHit hvJ
      omega
    · have hd := hKeep hvJ
      omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal hn
    have hb := hMarked hf
    by_cases hvJ : v ∈ J
    · have he := hHit hvJ
      omega
    · have hd := hKeep hvJ
      omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal hn
    have hb := hMarked hf
    by_cases hvJ : v ∈ J
    · have hd := hVDef hvJ
      omega
    · have hd := hKeep hvJ
      omega

open Classical in
theorem rank_twelve_no_p_five_global_grade_cap
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hFive : (H.filter fun x => spokes G H x = 8).card = 5) :
    ∀ v, bareDegree G v ≤ 10 := by
  intro v
  by_cases hv : v ∈ H
  · have hUpper := (bare_degree_le_independence_number G v).trans_eq hAlpha
    have hn12 : bareDegree G v ≠ 12 := rank_twelve_no_p_five_excludes_grade_twelve ctx hH hAlpha hP hFive hv
    by_contra! hn
    have hv11 : bareDegree G v = 11 := by omega
    have hv5 := rank_twelve_no_p_five_eleven_spokes_le_five ctx hH hAlpha hP hFive hv hv11
    let U := H.filter fun x => spokes G H x = 8
    let A := bareRow G v
    have hNone (u : Fin 67) (hu : u ∈ U) : ¬ Bare G v u := by
      obtain ⟨huH,hu8⟩ := mem_filter.mp hu
      exact rank_twelve_no_p_five_grade_eleven_has_no_marked_bare_neighbour
        ctx hH hAlpha hP hFive hv hv11 huH hu8
    have hEmpty : A ∩ U = ∅ := eq_empty_iff_forall_notMem.mpr (fun u hu =>
      hNone u (mem_inter.mp hu).2 (mem_filter.mp (mem_inter.mp hu).1).2)
    have hSub : A ∩ H ⊆ (H \ U).erase v := by
      intro u hu
      obtain ⟨huA,huH⟩ := mem_inter.mp hu
      have hBare := (mem_filter.mp huA).2
      exact mem_erase.mpr ⟨hBare.1.ne.symm,mem_sdiff.mpr ⟨huH,fun huU => hNone u huU hBare⟩⟩
    have hH7 := card_le_card hSub
    have hvU : v ∉ U := fun hvU => by have := (mem_filter.mp hvU).2; omega
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hv,hvU⟩),card_sdiff_of_subset (filter_subset _ _),hH,
      show U.card = 5 from hFive] at hH7
    have hCut := (bare_row_cut (G := G) (H := H) v).1
    change (A ∩ H).card + spokes G H v = bareDegree G v at hCut
    have hv4 : 4 ≤ spokes G H v := by omega
    obtain ⟨J,m,hJ,hLocal,hChain,hSize,_,hLow,_⟩ := rank_twelve_bare_row_local_successor_profile (H := H) v
    have hTop := hJ.card_le_indepNum.trans_eq hAlpha
    have hGain := enlargement_chain_high_count (H := U) hChain
    change (J ∩ U).card + ((A ∩ U) \ J).card ≤ (A ∩ U).card + 2 * m at hGain
    rw [hEmpty,empty_sdiff,card_empty,add_zero,zero_add] at hGain
    have hvJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
    have hBudget {f : ℕ} (hf : f ≤ effective G J) :
        f + 5 + bareContacts G (J \ H) v ≤ 5 * J.card + 26 + 2 * (J ∩ U).card := by
      have hb := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hJ hv hvJ hf
      change f + U.card + bareContacts G (J \ H) v + _ + _ + _ ≤
        5 * J.card + 26 + (if spokes G H v = 8 then 1 else 0) + 2 * (J ∩ U).card at hb
      rw [show U.card = 5 from hFive,if_neg (show spokes G H v ≠ 8 by omega)] at hb
      omega
    rcases (show J.card = 11 ∨ J.card = 12 by omega) with h11 | h12
    · have hf := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal h11
      have hb := hBudget hf
      omega
    · have hf := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal h12
      have hb := hBudget hf
      omega
  · exact (ctx.lowGrade v hv).trans (by decide)

#print axioms rank_twelve_no_p_five_grade_eleven_has_no_marked_bare_neighbour
#print axioms rank_twelve_no_p_five_global_grade_cap
end Erdos151.Order67
