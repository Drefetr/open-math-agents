import Order67ThirteenHighTwelveNoPEightMixedIsolateOnePairFiveSinglesRound4
import Order67PEmptyLowPuritySuccessors
/-! Each leaf probe in the one-pair profile has no low excess. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bare_row_cut)
open ThirteenHighThirteen (raw_sum_ge_floor_add_center_excess)
open RankTwelveCrossing (flipBare)
open Classical in
theorem EightMixedProbe.one_isolate_pair_saturated_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hup : Bare G u p) (hI1 : (noPEightIsolates G H).card = 1)
    (hM2 : (noPEightPairMembers G H).card = 2) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    let J := K.anchors
    (J ∩ U).card = 6 ∧ (J ∩ noPEightIsolates G H).card = 1 ∧
    (∀ q ∈ X, q ≠ p → noPMixedLeaves G H q ⊆ J) ∧
    (∀ t, t ∉ J → t ≠ u → bareContacts G J t ≤ 2) ∧
    (∀ l ∉ H, bareContacts G (J ∩ H) l ≤ 2) := by
  intro U X J
  let I := noPEightIsolates G H
  let M := noPEightPairMembers G H
  let S := J ∩ H
  let T := J ∩ X
  obtain ⟨_,hPositive,_⟩ := K.isolate_count_and_two_profile_round4 ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup
  have hJ6 : (J ∩ U).card = 6 := hPositive (by omega)
  have hU2 : (U \ J).card = 2 := by
    have hh := card_sdiff_add_card_inter U J
    rw [inter_comm U J] at hh
    change U.card = 8 at h8
    omega
  have huL : u ∈ noPMixedLeaves G H p := mem_filter.mpr ⟨mem_filter.mpr ⟨huH,hu8⟩,flipBare hup⟩
  have hDis := no_p_mixed_leaf_set_disjoint_pairs ctx hH hAlpha hP hpH hp8
  have huNotM : u ∉ M := fun h => Finset.disjoint_left.mp hDis huL h
  change M.card = 2 at hM2
  obtain ⟨x,hxM⟩ := card_pos.mp (by omega : 0 < M.card)
  obtain ⟨y,hyM,hxy⟩ := no_p_eight_pair_has_mate hxM
  have hOmit : ∃ z ∈ M, z ∉ J := by
    by_cases hxJ : x ∈ J
    · exact ⟨y,hyM,fun hyJ => K.indep hxJ hyJ hxy.1.ne hxy.1⟩
    · exact ⟨x,hxM,hxJ⟩
  obtain ⟨z,hzM,hzJ⟩ := hOmit
  have hzU := (mem_filter.mp hzM).1
  have hzu : z ≠ u := fun he => huNotM (he ▸ hzM)
  have hPairSub : ({u,z} : Finset (Fin 67)) ⊆ U \ J := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨huH,hu8⟩,K.root_omitted⟩
    · exact mem_sdiff.mpr ⟨hzU,hzJ⟩
  have hPairCard : ({u,z} : Finset (Fin 67)).card = 2 := by simp [Ne.symm hzu]
  have hPair : ({u,z} : Finset (Fin 67)) = U \ J :=
    eq_of_subset_of_card_le hPairSub (by rw [hPairCard,hU2])
  change I.card = 1 at hI1
  obtain ⟨a,haI⟩ := card_pos.mp (by omega : 0 < I.card)
  have haU := (mem_filter.mp haI).1
  have ha0 : bareContacts G H a = 0 := (mem_filter.mp haI).2
  have hau : a ≠ u := by
    intro he
    subst a
    have hh : 0 < bareContacts G H u := card_pos.mpr ⟨p,mem_filter.mpr ⟨hpH,hup⟩⟩
    omega
  have haz : a ≠ z := by
    intro he
    subst a
    obtain ⟨w,hwM,hzw⟩ := no_p_eight_pair_has_mate hzM
    have hwH := (mem_filter.mp (mem_filter.mp hwM).1).1
    have hh : 0 < bareContacts G H z := card_pos.mpr ⟨w,mem_filter.mpr ⟨hwH,hzw⟩⟩
    omega
  have haJ : a ∈ J := by
    by_contra haJ
    have hh : a ∈ ({u,z} : Finset (Fin 67)) := hPair.symm ▸ mem_sdiff.mpr ⟨haU,haJ⟩
    simp only [mem_insert,mem_singleton] at hh
    exact hh.elim hau haz
  have hIselect : (J ∩ I).card = 1 := by
    have hh := card_le_card (show J ∩ I ⊆ I from inter_subset_right)
    have hp : 0 < (J ∩ I).card := card_pos.mpr ⟨a,mem_inter.mpr ⟨haJ,haI⟩⟩
    omega
  have hOther (q : Fin 67) (hqX : q ∈ X) (hqp : q ≠ p) : noPMixedLeaves G H q ⊆ J := by
    intro t ht
    by_contra htJ
    have htU := (mem_filter.mp ht).1
    have htPair : t ∈ ({u,z} : Finset (Fin 67)) := hPair.symm ▸ mem_sdiff.mpr ⟨htU,htJ⟩
    simp only [mem_insert,mem_singleton] at htPair
    rcases htPair with he | he
    · subst t
      have hqH := (mem_sdiff.mp hqX).1
      exact Finset.disjoint_left.mp (no_p_mixed_leaves_disjoint ctx hH hAlpha hP hqH hpH hqp) ht huL
    · subst t
      have hqH := (mem_sdiff.mp hqX).1
      have hq8 : spokes G H q ≠ 8 := fun he => (mem_sdiff.mp hqX).2 (mem_filter.mpr ⟨hqH,he⟩)
      exact Finset.disjoint_left.mp (no_p_mixed_leaf_set_disjoint_pairs ctx hH hAlpha hP hqH hq8) ht hzM
  have hWidth := (K.exterior_crossing_lower hH h8 huH hu8).1
  change T.card + (J ∩ U).card = 7 at hWidth
  have hT1 : T.card = 1 := by omega
  have hpT : p ∈ T := mem_inter.mpr ⟨K.center_selected,mem_sdiff.mpr ⟨hpH,fun h => hp8 (mem_filter.mp h).2⟩⟩
  have hT : T = {p} := by
    obtain ⟨r,hr⟩ := card_eq_one.mp hT1
    have he : p = r := by rw [hr] at hpT; exact mem_singleton.mp hpT
    simpa [he] using hr
  have haH := (mem_filter.mp haU).1
  have ha8 := (mem_filter.mp haU).2
  have haGrade : bareDegree G a = 8 := by
    obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) a
    omega
  have hCap (t : Fin 67) (ht : t ∈ S) :
      bareDegree G t + (if t = a then 1 else 0) ≤ 9 + (if t = p then 1 else 0) := by
    by_cases hta : t = a
    · subst t
      have hap : a ≠ p := fun he => hp8 (he ▸ ha8)
      simp [haGrade,hap]
    · simp only [if_neg hta,add_zero]
      by_cases htp : t = p
      · subst t
        have hh := rank_twelve_no_p_eight_mark_grade_le_ten ctx hH hAlpha hP h8 hpH
        simpa using hh
      · simp only [if_neg htp,add_zero]
        have htH := (mem_inter.mp ht).2
        have htU : t ∈ U := by
          by_contra hn
          have htT : t ∈ T := mem_inter.mpr ⟨(mem_inter.mp ht).1,mem_sdiff.mpr ⟨htH,hn⟩⟩
          rw [hT] at htT
          exact htp (mem_singleton.mp htT)
        have hh := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP htH
        have ht8 := (mem_filter.mp htU).2
        omega
  have hSum := sum_le_sum hCap
  have haS : a ∈ S := mem_inter.mpr ⟨haJ,haH⟩
  have hpS : p ∈ S := mem_inter.mpr ⟨K.center_selected,hpH⟩
  have hS7 : S.card = 7 := K.width
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,hS7] at hSum
  simp only [sum_ite_eq',mem_filter,mem_univ,true_and] at hSum
  simp only [haS,hpS,if_true] at hSum
  have hHigh : (∑ t ∈ S, bareDegree G t) ≤ 63 := by omega
  have hJ12 : J.card = 12 := K.card
  have hLowCard : (J \ H).card = 5 := by
    have hh := card_sdiff_add_card_inter J H
    change (J \ H).card + S.card = J.card at hh
    omega
  have hRawCap := ctx.raw_partition_bound J
  change (∑ t ∈ J, bareDegree G t) ≤ 5 * (J \ H).card + ∑ t ∈ S, bareDegree G t at hRawCap
  have hRawUpper : (∑ t ∈ J, bareDegree G t) ≤ 88 := by omega
  have hFloor := effective_floor_at_local_twelve ctx.fourFree ctx.no14 K.indep
    (ordinary_local_of_maximum_independent K.indep (K.card.trans hAlpha.symm)) K.card
  have hRawEq := bareDegree_sum_eq_effective_add_excess K.indep
  have hpHit : 0 < bareContacts G S u := card_pos.mpr ⟨p,mem_filter.mpr ⟨hpS,hup⟩⟩
  have hSplit := bareContacts_partition (G := G) (I := J) (H := H) u
  have hu6 : 6 ≤ bareContacts G J u := by
    change bareContacts G (J \ H) u + bareContacts G S u = bareContacts G J u at hSplit
    have hRet : bareContacts G (J \ H) u = 5 := K.retained
    omega
  let E := univ \ J
  let f : Fin 67 → Nat := fun t => bareContacts G J t - 2
  have huE : u ∈ E := mem_sdiff.mpr ⟨mem_univ _,K.root_omitted⟩
  have huEx : 4 ≤ f u := by dsimp [f]; omega
  change 84 ≤ ∑ t ∈ E, min (bareContacts G J t) 2 at hFloor
  change (∑ t ∈ J, bareDegree G t) = (∑ t ∈ E, min (bareContacts G J t) 2) +
    (∑ t ∈ E, f t) at hRawEq
  have hEx : (∑ t ∈ E, f t) ≤ 4 := by omega
  have huErase := sum_erase_add E f huE
  have hRest : (∑ t ∈ E.erase u, f t) = 0 := by omega
  have hNoEx (t : Fin 67) (htJ : t ∉ J) (htu : t ≠ u) : bareContacts G J t ≤ 2 := by
    have htE : t ∈ E.erase u := mem_erase.mpr ⟨htu,mem_sdiff.mpr ⟨mem_univ _,htJ⟩⟩
    have hh := single_le_sum (s := E.erase u) (f := f) (fun _ _ => Nat.zero_le _) htE
    rw [hRest] at hh
    dsimp [f] at hh
    omega
  have hLowCap (l : Fin 67) (hlH : l ∉ H) : bareContacts G (J ∩ H) l ≤ 2 := by
    by_cases hlJ : l ∈ J
    · have hEmpty : (J ∩ H).filter (Bare G l) = ∅ := by
        ext t
        constructor
        · intro ht
          have hlt := (mem_filter.mp ht).2
          exact False.elim (K.indep hlJ (mem_inter.mp (mem_filter.mp ht).1).1 hlt.1.ne hlt.1)
        · intro ht; simp at ht
      change ((J ∩ H).filter (Bare G l)).card ≤ 2
      rw [hEmpty]; simp
    · have hlu : l ≠ u := fun he => hlH (he ▸ huH)
      have hh := hNoEx l hlJ hlu
      have hc := card_le_card (filter_subset_filter (Bare G l) (show J ∩ H ⊆ J from inter_subset_left))
      change bareContacts G (J ∩ H) l ≤ bareContacts G J l at hc
      omega
  exact ⟨hJ6,hIselect,hOther,hNoEx,hLowCap⟩
#print axioms EightMixedProbe.one_isolate_pair_saturated_round4
end Erdos151.Order67
