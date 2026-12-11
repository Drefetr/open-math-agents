import Order67ThirteenHighElevenZeroSixSpokeNineFivePure

/-! An ordinary-large eight-five high needs two nine-six bare mates. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit)
open TwelveHighEleven (nonbareOrdinary nonbare_ord_card nonbare_ord_no_triangle bare_row_union_nonbare_independent)

open Classical in
theorem rank_eleven_six_spoke_eight_five_ordinary_large_two_nine_six_mates
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu8 : bareDegree G u = 8) (hu5 : spokes G H u = 5)
    (hDegree : 11 ≤ G.degree u) :
    2 ≤ ((bareRow G u ∩ H).filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card := by
  let A := bareRow G u
  let S := A ∩ H
  let E := nonbareOrdinary G u
  have hE := nonbare_ord_card (G := G) u
  change E.card + bareDegree G u = G.degree u at hE
  obtain ⟨x,hx,y,hy,hxy,hMiss⟩ : ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra! hn
    obtain ⟨T,hTE,hT3⟩ := exists_subset_card_eq (show 3 ≤ E.card by omega)
    exact nonbare_ord_no_triangle c.fourFree u (coe_subset.mpr hTE)
      ⟨fun x hx y hy hne => hn x (hTE hx) y (hTE hy) hne,hT3⟩
  let T : Finset (Fin 67) := {x,y}
  let J := A ∪ T
  have hTI : G.IsIndepSet T :=
    indep_insert_of_misses (by simp) (fun z hz => by rw [mem_singleton.mp hz]; exact hMiss)
  have hTE : T ⊆ E := insert_subset hx (singleton_subset_iff.mpr hy)
  obtain ⟨hJ,hDis⟩ := bare_row_union_nonbare_independent hTI hTE
  change G.IsIndepSet J at hJ
  have hA8 : A.card = 8 := (TwelveHighUpper.bare_row_card u).trans hu8
  have hS3 : S.card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at h
    omega
  have hAL : (A \ H).card = 5 := by
    have h := card_sdiff_add_card_inter A H
    change _ + S.card = A.card at h
    omega
  have hTC : T.card = 2 := card_pair hxy
  have hJ10 : J.card = 10 := by
    change (A ∪ T).card = _
    rw [card_union_of_disjoint hDis,hA8,hTC]
  have hSub : J ∩ H ⊆ (A ∩ H) ∪ T := by
    intro x hx
    obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
    exact (mem_union.mp hxI).elim
      (fun h => mem_union_left _ (mem_inter.mpr ⟨h,hxH⟩)) (mem_union_right _)
  have hWidth := (card_le_card hSub).trans (card_union_le _ _)
  change (J ∩ H).card ≤ S.card + T.card at hWidth
  have hLo : 5 ≤ bareContacts G (J \ H) u := hAL ▸ card_le_card (fun z hz =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩,
      (mem_filter.mp (mem_sdiff.mp hz).1).2⟩)
  have hCont : 8 ≤ bareContacts G J u := hA8 ▸ card_le_card (fun z hz =>
    mem_filter.mpr ⟨mem_union_left _ hz,(mem_filter.mp hz).2⟩)
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hLoc := rank_eleven_six_spoke_ten_local_of_four_retained_lows c hH hAlpha hSp
    (fun z hz => (hGrade z hz).trans (Nat.le_add_right _ _)) hu hJ hJ10 (by omega)
  have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc hJ10
  have hb := c.raw_partition_bound J
  have hPart := card_sdiff_add_card_inter J H
  have hHi := sum_le_sum (s := J ∩ H) (g := fun _ => 9) (fun z hz => hGrade z (mem_inter.mp hz).2)
  rw [sum_const,smul_eq_mul] at hHi
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ z ∈ J, bareDegree G z) = effective G J + _ at hRaw
  have hEx := single_le_sum (s := univ \ J) (f := fun z => bareContacts G J z - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huI⟩)
  have hJ5 : (J ∩ H).card = 5 := by omega
  have hD0 := rank_eleven_six_spoke_deficit (I := J) hSp
  have hMark := c.marked_budget hJ (mem_sdiff.mpr ⟨hu,huI⟩)
  let δ (a : Fin 67) := 6 - spokes G H a
  have hBudget : ∑ a ∈ J ∩ H, δ a ≤ 3 := by
    unfold δ
    omega
  have hBoth : T ⊆ H := by
    have hSub : J ∩ H ⊆ S ∪ (T ∩ H) := by
      intro z hz
      obtain ⟨hzJ,hzH⟩ := mem_inter.mp hz
      exact (mem_union.mp hzJ).elim
        (fun h => mem_union_left _ (mem_inter.mpr ⟨h,hzH⟩))
        (fun h => mem_union_right _ (mem_inter.mpr ⟨h,hzH⟩))
    have h := (card_le_card hSub).trans (card_union_le _ _)
    have hEq := eq_of_subset_of_card_le (inter_subset_left : T ∩ H ⊆ T)
      (show T.card ≤ (T ∩ H).card by omega)
    exact hEq ▸ (inter_subset_right : T ∩ H ⊆ H)
  have hTJ : T ⊆ J ∩ H := fun z hz => mem_inter.mpr ⟨mem_union_right _ hz,hBoth hz⟩
  have hSJ : S ⊆ J ∩ H := fun z hz =>
    mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hz).1,(mem_inter.mp hz).2⟩
  let P := (J ∩ H).filter (fun a => bareDegree G a = 9)
  let K := T.filter (fun a => bareDegree G a = 9)
  let B := S.filter (fun a => bareDegree G a = 9)
  have hHi9 (z : Fin 67) (hz : z ∈ J ∩ H) : bareDegree G z ≤ 8 + (if z ∈ P then 1 else 0) := by
    have h := hGrade z (mem_inter.mp hz).2
    by_cases h9 : bareDegree G z = 9
    · simp [P,h9,hz]
    · simp [P,h9]
      omega
  have hSum := sum_le_sum hHi9
  have he : (J ∩ H).filter (fun z => z ∈ P) = P := by ext z; simp [P]
  rw [sum_add_distrib,←sum_filter,he,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hSum
  have hP4 : 4 ≤ P.card := by omega
  have hPB : P ⊆ B ∪ K := by
    intro z hz
    obtain ⟨hzJH,hz9⟩ := mem_filter.mp hz
    obtain ⟨hzJ,hzH⟩ := mem_inter.mp hzJH
    exact (mem_union.mp hzJ).elim
      (fun h => mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨h,hzH⟩,hz9⟩))
      (fun h => mem_union_right _ (mem_filter.mpr ⟨h,hz9⟩))
  have hCard := (card_le_card hPB).trans (card_union_le _ _)
  have hBS : B ⊆ S := filter_subset _ _
  have hB3 := card_le_card hBS
  have hKcost (z : Fin 67) (hz : z ∈ K) : 2 ≤ δ z := by
    obtain ⟨hzT,hz9⟩ := mem_filter.mp hz
    have hzE := hTE hzT
    have hzH := hBoth hzT
    have hb := (mem_filter.mp hzE).2
    have hadj := ((G.mem_neighborFinset u z).mp (mem_filter.mp hzE).1)
    have hs := hSp z hzH
    have hImp : ¬ PureAt G z := by
      intro h
      have hzu := h u hadj.symm
      exact hb ⟨hzu.1.symm,fun ⟨w,hwu,hwz⟩ => hzu.2 ⟨w,hwz,hwu⟩⟩
    change 2 ≤ 6 - spokes G H z
    by_contra! hn
    by_cases h5 : spokes G H z = 5
    · exact hImp (rank_eleven_six_spoke_nine_five_pure c hH hAlpha hSp hGrade hzH hz9 h5)
    have h6 : spokes G H z = 6 := by omega
    exact hImp (rank_eleven_six_spoke_nine_six_pure c hH hAlpha hSp
      (fun a ha => (hGrade a ha).trans (Nat.le_add_right _ _)) hzH hz9 h6)
  have hKJ : K ⊆ J ∩ H := (filter_subset _ _).trans hTJ
  have hKSum := sum_le_sum (s := K) (f := fun _ => 2) hKcost
  rw [sum_const,smul_eq_mul] at hKSum
  have hKUp := sum_le_sum_of_subset_of_nonneg hKJ (f := δ) (fun _ _ _ => Nat.zero_le _)
  have hK1 : K.card = 1 := by omega
  have hSall : B = S := eq_of_subset_of_card_le hBS (by omega)
  have hDisjoint : Disjoint S K := disjoint_left.mpr fun z hz hzk =>
    disjoint_left.mp hDis (mem_inter.mp hz).1 (mem_filter.mp hzk).1
  have hUS := sum_le_sum_of_subset_of_nonneg (union_subset hSJ hKJ)
    (f := δ) (fun _ _ _ => Nat.zero_le _)
  rw [sum_union hDisjoint] at hUS
  have hSD : ∑ z ∈ S, δ z ≤ 1 := by omega
  let N := S.filter (fun z => spokes G H z ≠ 6)
  have hNS : N ⊆ S := filter_subset _ _
  have hN := sum_le_sum (s := N) (f := fun _ => 1) (g := δ) (fun z hz => by
    have hn := (mem_filter.mp hz).2
    have hp := hSp z (mem_inter.mp (hNS hz)).2
    change 1 ≤ 6 - spokes G H z
    omega)
  rw [sum_const,smul_eq_mul,mul_one] at hN
  have hNsum := sum_le_sum_of_subset_of_nonneg hNS (f := δ) (fun _ _ _ => Nat.zero_le _)
  let R := S.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 6)
  have hR : S.filter (fun z => ¬ spokes G H z ≠ 6) = R := by
    ext z
    simp only [R,mem_filter,not_not]
    constructor
    · rintro ⟨hz,hs⟩
      have hB : z ∈ B := hSall.symm ▸ hz
      exact ⟨hz,(mem_filter.mp hB).2,hs⟩
    · rintro ⟨hz,_,hs⟩
      exact ⟨hz,hs⟩
  have hParts := card_filter_add_card_filter_not (s := S) (fun z => spokes G H z ≠ 6)
  rw [hR] at hParts
  change N.card + R.card = S.card at hParts
  change 2 ≤ R.card
  omega

#print axioms rank_eleven_six_spoke_eight_five_ordinary_large_two_nine_six_mates
end Erdos151.Order67
