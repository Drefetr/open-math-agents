import Order67ThirteenHighElevenOneSmallTenFiveNotLocal

/-! Counting the retained rows from a small-star (10,5) residual high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_one_eight_small_star_ten_five_no_successor
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p q w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hp3 : spokes G H p = 3)
    (hq : q ∈ (H \ insert p (isolates G H)) \ H.filter (Bare G p))
    (hw : w ∈ (H \ insert p (isolates G H)) \ H.filter (Bare G p))
    (hqw : q ≠ w) (hMiss : ¬ G.Adj q w)
    (hq10 : bareDegree G q = 10) (hq5 : spokes G H q = 5)
    (hw10 : bareDegree G w = 10) (hw5 : spokes G H w = 5)
    (hJ : G.IsIndepSet J) (hChain : EnlargementChain (bareRow G q) J 1) : False := by
  let U := isolates G H
  let S := H.filter (Bare G p)
  let W := (H \ insert p U) \ S
  let A := bareRow G q
  let R := A ∩ H
  let F := J ∩ H
  let V := J ∩ U
  let Z := J ∩ W
  let Y := J ∩ S
  let d := fun x => 7 - spokes G H x
  let δ := sevenDeficit G H J
  let B := ∑ x ∈ J, bareDegree G x
  obtain ⟨_,_,hS8,hW,_,hAdj⟩ :=
    rank_eleven_one_eight_grade_eleven_high_split c hH hAlpha hOne hp hp11
  change W.card = spokes G H p at hW
  change S.card + spokes G H p = 11 at hS8
  rw [hp3] at hW hS8
  have hS8' : S.card = 8 := by omega
  have hqH := (mem_sdiff.mp (mem_sdiff.mp hq).1).1
  have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card q).trans hq10
  have hR5 : R.card = 5 := by
    have h := (bare_row_cut (G := G) (H := H) q).1
    change R.card + spokes G H q = bareDegree G q at h
    omega
  have hqU : q ∉ U := fun h => (mem_sdiff.mp (mem_sdiff.mp hq).1).2 (mem_insert_of_mem h)
  have hJ11 : J.card = 11 := by have h := (enlargement_chain_bounds hChain).1; change J.card = A.card + 1 at h; omega
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change F.card + (R \ J).card ≤ R.card + 2 * 1 at hWidth
  have hLost := (enlargement_chain_bounds hChain).2.1
  change (A \ J).card ≤ 1 at hLost
  have hpq : p ≠ q := fun e => (mem_sdiff.mp (mem_sdiff.mp hq).1).2 (mem_insert.mpr (Or.inl e.symm))
  have hpB : p ∉ A := fun h => (mem_sdiff.mp hq).2 ((hAdj q hqH).mp (mem_filter.mp h).2.1.symm)
  have hqB : q ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hwB : w ∉ A := fun h => hMiss (mem_filter.mp h).2.1
  have hT : R \ S ⊆ (W.erase q).erase w := by
    intro x hx
    obtain ⟨hxR,hxS⟩ := mem_sdiff.mp hx
    obtain ⟨hxA,hxH⟩ := mem_inter.mp hxR
    have hxU : x ∉ U := fun h => hIso x h q hqH (mem_filter.mp hxA).2.1.symm
    have hxp : x ≠ p := fun e => hpB (e ▸ hxA)
    have hxW : x ∈ W := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxH,
      fun h => (mem_insert.mp h).elim hxp hxU⟩,hxS⟩
    exact mem_erase.mpr ⟨fun e => hwB (e ▸ hxA),
      mem_erase.mpr ⟨fun e => hqB (e ▸ hxA),hxW⟩⟩
  have hT1 := card_le_card hT
  rw [card_erase_of_mem (mem_erase.mpr ⟨hqw.symm,hw⟩),card_erase_of_mem hq,hW] at hT1
  have hTle : (R \ S).card ≤ 1 := by omega
  have hYS3 : 3 ≤ Y.card := by
    have h1 := card_sdiff_add_card_inter R S
    have h2 := card_sdiff_add_card_inter (R ∩ S) J
    have h3 := (card_le_card (sdiff_subset_sdiff_left J
      (inter_subset_left.trans (inter_subset_left : R ⊆ A) : R ∩ S ⊆ A))).trans hLost
    have hSub : (R ∩ S) ∩ J ⊆ Y := fun x hx =>
      mem_inter.mpr ⟨(mem_inter.mp hx).2,(mem_inter.mp (mem_inter.mp hx).1).2⟩
    have h4 := card_le_card hSub
    omega
  have hpJ : p ∉ J := by
    intro hpJ
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Y.card by omega)
    have hpx := (mem_filter.mp (mem_inter.mp hx).2).2.1
    exact hJ hpJ (mem_inter.mp hx).1 hpx.ne hpx
  have hr : 4 ≤ bareContacts G (J \ H) q := by
    let L := A \ H
    have hL5 : L.card = 5 := by
      have h := card_sdiff_add_card_inter A H
      change L.card + R.card = A.card at h
      omega
    have hS := card_sdiff_add_card_inter L J
    have hD := (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : L ⊆ A))).trans hLost
    change (L \ J).card ≤ 1 at hD
    have hC : L ∩ J ⊆ (J \ H).filter (Bare G q) := fun x hx =>
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hx).2,
        (mem_sdiff.mp (mem_inter.mp hx).1).2⟩,(mem_filter.mp (mem_sdiff.mp (mem_inter.mp hx).1).1).2⟩
    have h := card_le_card hC
    change (L ∩ J).card ≤ bareContacts G (J \ H) q at h
    omega
  have hqJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) q)
  have hContacts : 9 ≤ bareContacts G J q := by
    have hP := card_sdiff_add_card_inter A J
    have hC : A ∩ J ⊆ J.filter (Bare G q) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
    have h := card_le_card hC
    change (A ∩ J).card ≤ bareContacts G J q at h
    omega
  have hpCont : Y.card ≤ bareContacts G J p := card_le_card (fun x hx =>
    mem_filter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).2⟩)
  have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
  have hδcap : δ ≤ 1 + 3 * V.card := by
    have h := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨hqH,hqJ⟩)
    rw [hJ11,hOne,if_neg hqU] at h
    change effective G J + bareContacts G (J \ H) q + δ + 2 * 1 ≤ 5 * 11 + 26 + 3 * V.card + 0 at h
    omega
  have hPair : ({q,p} : Finset (Fin 67)) ⊆ univ \ J :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _,hqJ⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,hpJ⟩))
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G J x - 2)
    hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using Ne.symm hpq),sum_singleton] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change B = effective G J + _ at hRaw
  have hF : F = (Y ∪ Z) ∪ V := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
      by_cases hxU : x ∈ U
      · exact mem_union_right _ (mem_inter.mpr ⟨hxJ,hxU⟩)
      · by_cases hxS : x ∈ S
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hxJ,hxS⟩))
        · have hxp : x ≠ p := fun he => hpJ (he ▸ hxJ)
          have hxW : x ∈ W := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxU⟩,hxS⟩
          exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hxJ,hxW⟩))
    · intro hx
      rcases mem_union.mp hx with h | h
      · rcases mem_union.mp h with h | h
        · exact mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_filter.mp (mem_inter.mp h).2).1⟩
        · exact mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h).2).1).1⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp h).1,isolates_subset (mem_inter.mp h).2⟩
  have hYZ : Disjoint Y Z := disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp (mem_inter.mp hy).2).2 (mem_inter.mp hx).2
  have hYV : Disjoint Y V := disjoint_left.mpr fun x hx hv =>
    hIso x (mem_inter.mp hv).2 p hp (mem_filter.mp (mem_inter.mp hx).2).2.1.symm
  have hZV : Disjoint Z V := disjoint_left.mpr fun x hx hv =>
    (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hx).2).1).2 (mem_insert_of_mem (mem_inter.mp hv).2)
  have hDis : Disjoint (Y ∪ Z) V := disjoint_union_left.mpr ⟨hYV,hZV⟩
  have hFcard : F.card = Y.card + Z.card + V.card := by
    rw [hF,card_union_of_disjoint hDis,card_union_of_disjoint hYZ]
  have hV1 : V.card ≤ 1 := (card_le_card inter_subset_right).trans_eq hOne
  have hZW : Z ⊆ W.erase q := fun x hx =>
    mem_erase.mpr ⟨fun h => hqJ (h ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
  have hZ2 := card_le_card hZW
  rw [card_erase_of_mem hq,hW] at hZ2
  have hZsmall (hwJ : w ∉ J) : Z.card ≤ 1 := by
    have hSub : Z ⊆ (W.erase q).erase w := fun x hx =>
      mem_erase.mpr ⟨fun h => hwJ (h ▸ (mem_inter.mp hx).1),hZW hx⟩
    have h := card_le_card hSub
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hqw,hw⟩),card_erase_of_mem hq,hW] at h
    exact h
  have hYsum := sum_le_sum (s := Y) (g := fun _ => 9) (fun x hx =>
    rank_eleven_one_eight_star_grade_cap c hH hAlpha hOne hp hp11 (mem_inter.mp hx).2)
  have hVsum : (∑ x ∈ V, bareDegree G x) = V.card * 8 := by
    calc
      _ = ∑ _x ∈ V, (8 : ℕ) := sum_congr rfl fun x hx =>
        rank_eleven_isolated_high_grade_eight hIso (mem_inter.mp hx).2
      _ = _ := by rw [sum_const,smul_eq_mul]
  have hLsum := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hYsum hLsum
  have hPart := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hPart
  change _ + (∑ x ∈ F, bareDegree G x) = B at hPart
  rw [hF,sum_union hDis,sum_union hYZ,hVsum] at hPart
  have hLcard := card_sdiff_add_card_inter J H
  change (J \ H).card + F.card = J.card at hLcard
  have hBbound (i : ℕ) (hZ : (∑ x ∈ Z, bareDegree G x) ≤ 9 * Z.card + i) :
      B + V.card ≤ 55 + 4 * F.card + i := by omega
  have hZ11 := sum_le_sum (s := Z) (g := fun _ => 11)
    (fun x _ => (bare_degree_le_independence_number G x).trans_eq hAlpha)
  rw [sum_const,smul_eq_mul] at hZ11
  have hZbase : (∑ x ∈ Z, bareDegree G x) ≤ 9 * Z.card + 3 := by
    by_cases hwJ : w ∈ J
    · have hwZ : w ∈ Z := mem_inter.mpr ⟨hwJ,hw⟩
      have hZrest := sum_le_sum (s := Z.erase w) (g := fun _ => 11)
        (fun x _ => (bare_degree_le_independence_number G x).trans_eq hAlpha)
      rw [sum_const,smul_eq_mul,card_erase_of_mem hwZ] at hZrest
      have hAdd := sum_erase_add (f := bareDegree G) Z hwZ
      omega
    · have := hZsmall hwJ
      omega
  have hBbase := hBbound 3 hZbase
  have ht6 : 6 ≤ F.card := by omega
  by_cases hk : V.card = 0
  · have hwJ : w ∉ J := by
      intro hwJ
      have hwH := (mem_sdiff.mp (mem_sdiff.mp hw).1).1
      have hd := single_le_sum (s := F) (f := d) (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hwJ,hwH⟩)
      change 7 - spokes G H w ≤ δ at hd
      omega
    have hz1 := hZsmall hwJ
    have hGrade (x : Fin 67) (hx : x ∈ Z) : bareDegree G x ≤ 10 := by
      obtain ⟨hxJ,hxW⟩ := mem_inter.mp hx
      have hxH := (mem_sdiff.mp (mem_sdiff.mp hxW).1).1
      have hCap := (bare_degree_le_independence_number G x).trans_eq hAlpha
      have hDx := single_le_sum (s := F) (f := d) (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hxJ,hxH⟩)
      change 7 - spokes G H x ≤ δ at hDx
      by_contra! h
      have hx11 : bareDegree G x = 11 := by omega
      have hc := rank_eleven_one_eight_grade_eleven_spokes_le_four c hH hAlpha hOne hxH hx11
      omega
    have hZ10 := sum_le_sum (s := Z) (g := fun _ => 10) hGrade
    rw [sum_const,smul_eq_mul] at hZ10
    have hB1 := hBbound 1 (by omega)
    omega
  have hk1 : V.card = 1 := by omega
  have ht7 : F.card = 7 := by omega
  have hZ1 : Z.card ≤ 1 := by
    by_contra! h2
    have hwJ : w ∈ J := by by_contra hh; have := hZsmall hh; omega
    have hY4 : Y.card = 4 := by omega
    have hwH := (mem_sdiff.mp (mem_sdiff.mp hw).1).1
    have hSub : H.filter (Bare G w) ⊆ S \ Y := by
      intro x hx
      obtain ⟨hxH,hwx⟩ := mem_filter.mp hx
      have hxp : x ≠ p := fun h => (mem_sdiff.mp hw).2 ((hAdj w hwH).mp (h ▸ hwx.1).symm)
      have hxU : x ∉ U := fun he => hIso x he w hwH hwx.1.symm
      have hxJ : x ∉ J := fun he => hJ hwJ he hwx.1.ne hwx.1
      have hxS : x ∈ S := by
        by_contra hn
        have hxW : x ∈ W := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxH,
          fun h => (mem_insert.mp h).elim hxp hxU⟩,hn⟩
        have hXQ : x ≠ q := fun h => hMiss (h ▸ hwx.1).symm
        have hzFull : Z = W.erase q := eq_of_subset_of_card_le hZW (by
          rw [card_erase_of_mem hq,hW]
          omega)
        have hxZ : x ∈ Z := hzFull.symm ▸ mem_erase.mpr ⟨hXQ,hxW⟩
        exact hxJ (mem_inter.mp hxZ).1
      exact mem_sdiff.mpr ⟨hxS,fun h => hxJ (mem_inter.mp h).1⟩
    have hCap := card_le_card hSub
    rw [card_sdiff_of_subset inter_subset_right,hS8',hY4] at hCap
    change bareContacts G H w ≤ 8 - 4 at hCap
    obtain ⟨hCut,hE⟩ := bare_row_cut (G := G) (H := H) w
    rw [hE,hw5,hw10] at hCut
    omega
  have hY5 : 5 ≤ Y.card := by omega
  have hGrade (x : Fin 67) (hx : x ∈ Z) : bareDegree G x ≤ 10 := by
    obtain ⟨hxJ,hxW⟩ := mem_inter.mp hx
    have hxH := (mem_sdiff.mp (mem_sdiff.mp hxW).1).1
    have hSub : H.filter (Bare G x) ⊆ (S \ Y) ∪ W.erase x := by
      intro z hz
      obtain ⟨hzH,hxz⟩ := mem_filter.mp hz
      have hzJ : z ∉ J := fun h => hJ hxJ h hxz.1.ne hxz.1
      by_cases hzS : z ∈ S
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hzS,fun h => hzJ (mem_inter.mp h).1⟩)
      · have hzp : z ≠ p := fun h => (mem_sdiff.mp hxW).2 ((hAdj x hxH).mp (h ▸ hxz.1).symm)
        have hzU : z ∉ U := fun he => hIso z he x hxH hxz.1.symm
        have hzW : z ∈ W := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hzH,
          fun h => (mem_insert.mp h).elim hzp hzU⟩,hzS⟩
        exact mem_union_right _ (mem_erase.mpr ⟨hxz.1.ne.symm,hzW⟩)
    have hRow := (card_le_card hSub).trans (card_union_le _ _)
    rw [card_sdiff_of_subset inter_subset_right,card_erase_of_mem hxW,hS8',hW] at hRow
    change bareContacts G H x ≤ 8 - Y.card + (3 - 1) at hRow
    have hCap := (bare_degree_le_independence_number G x).trans_eq hAlpha
    by_contra! h
    have hx11 : bareDegree G x = 11 := by omega
    have hc := rank_eleven_one_eight_grade_eleven_spokes_le_four c hH hAlpha hOne hxH hx11
    obtain ⟨hCut,hE⟩ := bare_row_cut (G := G) (H := H) x
    rw [hE,hx11] at hCut
    omega
  have hZ10 := sum_le_sum (s := Z) (g := fun _ => 10) hGrade
  rw [sum_const,smul_eq_mul] at hZ10
  have hB1 := hBbound 1 (by omega)
  omega

#print axioms rank_eleven_one_eight_small_star_ten_five_no_successor
end Erdos151.Order67
