import Order67ThirteenHighElevenOneLeafResidualExcess
import Order67ThirteenHighElevenOneLeafNoRemainder
import Order67ThirteenHighElevenOneSmallContacts

/-! A near ten-set around a grade-eight leaf cannot be ordinary local. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_one_eight_small_star_leaf_no_local_ten
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hp2 : spokes G H p ≤ 2) (hs : s ∈ H.filter (Bare G p)) (hs7 : spokes G H s = 7)
    (hNoA : ∀ x ∈ H.filter (Bare G p), ¬ (bareDegree G x = 9 ∧ spokes G H x = 7))
    (hWcap : spokes G H p = 2 → ∀ x ∈ (H \ insert p (isolates G H)) \ H.filter (Bare G p),
      bareDegree G x ≤ 9)
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10) (hLoc : OrdinaryLocal G J)
    (ht : (J ∩ H).card ≤ 4) (hr : 5 ≤ bareContacts G (J \ H) s) : False := by
  let U := isolates G H
  let S := H.filter (Bare G p)
  let W := (H \ insert p U) \ S
  let F := J ∩ H
  let Z := J ∩ W
  let V := J ∩ U
  let B := ∑ x ∈ J, bareDegree G x
  obtain ⟨hpU,_,_,hW,_,hAdj⟩ := rank_eleven_one_eight_grade_eleven_high_split c hH hAlpha hOne hp hp11
  change W.card = spokes G H p at hW
  change p ∉ U at hpU
  have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
  have hsJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ
    (by omega : 0 < bareContacts G (J \ H) s)
  have hsH := (mem_filter.mp hs).1
  have hps := (mem_filter.mp hs).2
  have hsp : Bare G s p := ⟨hps.1.symm,fun ⟨z,hsz,hzp⟩ => hps.2 ⟨z,hzp,hsz⟩⟩
  have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc hJ10
  have hk : V.card ≤ 1 := (card_le_card inter_subset_right).trans_eq hOne
  have hZsub : Z ⊆ W := inter_subset_right
  have hZcard := card_le_card hZsub
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ s,hsJ⟩)
  have hLe : bareContacts G (J \ H) s ≤ bareContacts G J s :=
    card_le_card (filter_subset_filter (Bare G s) (sdiff_subset : J \ H ⊆ J))
  have hEq := bareDegree_sum_eq_effective_add_excess hJ
  change B = effective G J + _ at hEq
  have hLsum := sum_le_sum (s := J \ H) (g := fun _ => 5)
    (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLsum
  have hPart := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hPart
  change _ + (∑ x ∈ F, bareDegree G x) = B at hPart
  have hCards := card_sdiff_add_card_inter J H
  change (J \ H).card + F.card = J.card at hCards
  change F.card ≤ 4 at ht
  by_cases hpSel : p ∈ J
  · have hDis : Disjoint V Z := disjoint_left.mpr fun x hx hy =>
      (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hy).2).1).2 (mem_insert_of_mem (mem_inter.mp hx).2)
    have hpVZ : p ∉ V ∪ Z := by
      simp only [V,Z,mem_union,mem_inter,not_or]
      exact ⟨fun h => hpU h.2,fun h =>
        (mem_sdiff.mp (mem_sdiff.mp h.2).1).2 (mem_insert_self _ _)⟩
    have hF : F = insert p (V ∪ Z) := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
        by_cases hxp : x = p
        · exact mem_insert.mpr (Or.inl hxp)
        · by_cases hxU : x ∈ U
          · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hxJ,hxU⟩))
          · have hxS : x ∉ S := fun h => hJ hpSel hxJ (fun he => hxp he.symm) (mem_filter.mp h).2.1
            have hxW : x ∈ W := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxH,
              fun h => (mem_insert.mp h).elim hxp hxU⟩,hxS⟩
            exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hxJ,hxW⟩))
      · intro hx
        rcases mem_insert.mp hx with rfl | h
        · exact mem_inter.mpr ⟨hpSel,hp⟩
        · rcases mem_union.mp h with h | h
          · exact mem_inter.mpr ⟨(mem_inter.mp h).1,isolates_subset (mem_inter.mp h).2⟩
          · obtain ⟨hxJ,hxW⟩ := mem_inter.mp h
            exact mem_inter.mpr ⟨hxJ,(mem_sdiff.mp (mem_sdiff.mp hxW).1).1⟩
    have hFcard : F.card = V.card + Z.card + 1 := by
      rw [hF,card_insert_of_notMem hpVZ,card_union_of_disjoint hDis]
    have hVsum : (∑ x ∈ V, bareDegree G x) = V.card * 8 := by
      calc
        _ = ∑ _x ∈ V, (8 : ℕ) := sum_congr rfl fun x hx =>
          rank_eleven_isolated_high_grade_eight hIso (mem_inter.mp hx).2
        _ = _ := by rw [sum_const,smul_eq_mul]
    rw [hF,sum_insert hpVZ,hp11,sum_union hDis,hVsum] at hPart
    have hsExtra : 6 ≤ bareContacts G J s := by
      have hh := bareContacts_partition (G := G) (I := J) (H := H) s
      have hPos : 0 < bareContacts G (J ∩ H) s :=
        card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_inter.mpr ⟨hpSel,hp⟩,hsp⟩⟩
      omega
    by_cases hpEq : spokes G H p = 2
    · have hZgrade (x : Fin 67) (hx : x ∈ Z) : bareDegree G x ≤ 9 :=
        hWcap hpEq x (mem_inter.mp hx).2
      have hZsum := sum_le_sum (s := Z) (g := fun _ => 9) hZgrade
      rw [sum_const,smul_eq_mul] at hZsum
      have hF4 : F.card = 4 := by omega
      have hZ2 : Z.card = 2 := by omega
      obtain ⟨q,w,hqw,hZeq⟩ := card_eq_two.mp hZ2
      have hq : q ∈ Z := hZeq.symm ▸ (by simp : q ∈ ({q,w} : Finset (Fin 67)))
      have hw : w ∈ Z := hZeq.symm ▸ (by simp : w ∈ ({q,w} : Finset (Fin 67)))
      have hqCap := hZgrade q hq
      have hwCap := hZgrade w hw
      rw [hZeq,sum_insert (by simpa using hqw),sum_singleton] at hPart
      have hq9 : bareDegree G q = 9 := by omega
      have hw9 : bareDegree G w = 9 := by omega
      obtain ⟨y,_,hyJ,hy7,hy3⟩ := rank_eleven_one_eight_two_residual_grade_nines_excess
        c hH hAlpha hOne hp hp11 hpEq hNoA (mem_inter.mp hq).2 (mem_inter.mp hw).2
        hqw hq9 hw9 hJ hpSel (mem_inter.mp hq).1 (mem_inter.mp hw).1
      have hsy : s ≠ y := fun h => by subst y; omega
      have hExcess := effective_sum_add_two_excess_le_bare_sum hJ hsJ hyJ hsy
      change effective G J + (bareContacts G J s - 2) + (bareContacts G J y - 2) ≤ B at hExcess
      omega
    · have hZsum := sum_le_sum (s := Z) (g := fun _ => 11)
        (fun x _ => (bare_degree_le_independence_number G x).trans_eq hAlpha)
      rw [sum_const,smul_eq_mul] at hZsum
      omega
  · by_cases hZero : Disjoint J W
    · have hCap := rank_eleven_one_eight_leaf_no_remainder_cap c hH hAlpha hOne hp hp11 hs hsJ hJ hpSel hZero
      change effective G J + bareContacts G (J \ H) s ≤
        5 * J.card + 2 * F.card + V.card + 2 * (1 + spokes G H p) + 2 at hCap
      omega
    · obtain ⟨w,hwJ,hwW⟩ := not_disjoint_iff.mp hZero
      let Y := J ∩ S
      have hF : F = (Y ∪ Z) ∪ V := by
        ext x
        constructor
        · intro hx
          obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
          by_cases hxU : x ∈ U
          · exact mem_union_right _ (mem_inter.mpr ⟨hxJ,hxU⟩)
          · by_cases hxS : x ∈ S
            · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hxJ,hxS⟩))
            · have hxp : x ≠ p := fun he => hpSel (he ▸ hxJ)
              have hxW : x ∈ W := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxH,
                fun h => (mem_insert.mp h).elim hxp hxU⟩,hxS⟩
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
      have hYgrade (x : Fin 67) (hx : x ∈ Y) : bareDegree G x ≤ 8 := by
        obtain ⟨hxJ,hxS⟩ := mem_inter.mp hx
        have hxH := (mem_filter.mp hxS).1
        have hxU : x ∉ U := fun he => hIso x he p hp (mem_filter.mp hxS).2.1.symm
        have hCap := c.spokesCap x hxH
        have hx7 : spokes G H x ≤ 7 := by
          by_contra! h
          exact hxU (mem_filter.mpr ⟨hxH,by omega⟩)
        have hSub : W.filter (Bare G x) ⊆ W.erase w := by
          intro y hy
          obtain ⟨hyW,hxy⟩ := mem_filter.mp hy
          exact mem_erase.mpr ⟨fun he => hJ hxJ (he.symm ▸ hwJ) hxy.1.ne hxy.1,hyW⟩
        have hWle := card_le_card hSub
        rw [card_erase_of_mem hwW,hW] at hWle
        change bareContacts G W x ≤ spokes G H p - 1 at hWle
        have he := rank_eleven_one_eight_star_bare_high_eq c hH hAlpha hOne hp hp11 hxS
        change bareContacts G H x = 1 + bareContacts G W x at he
        obtain ⟨hCut,hRow⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
        rw [hRow] at hCut
        have hMax := rank_eleven_one_eight_star_grade_cap c hH hAlpha hOne hp hp11 hxS
        by_contra! h
        exact hNoA x hxS ⟨by omega,by omega⟩
      have hYsum := sum_le_sum (s := Y) (g := fun _ => 8) hYgrade
      have hVsum := sum_le_sum (s := V) (g := fun _ => 8) (fun x hx =>
        (rank_eleven_isolated_high_grade_eight hIso (mem_inter.mp hx).2).le)
      rw [sum_const,smul_eq_mul] at hYsum hVsum
      rw [hF,sum_union hDis,sum_union hYZ] at hPart
      by_cases hcp : spokes G H p = 2
      · have hZsum := sum_le_sum (s := Z) (g := fun _ => 9)
          (fun x hx => hWcap hcp x (mem_inter.mp hx).2)
        rw [sum_const,smul_eq_mul] at hZsum
        omega
      · have hZsum := sum_le_sum (s := Z) (g := fun _ => 11)
          (fun x _ => (bare_degree_le_independence_number G x).trans_eq hAlpha)
        rw [sum_const,smul_eq_mul] at hZsum
        omega

#print axioms rank_eleven_one_eight_small_star_leaf_no_local_ten
end Erdos151.Order67
