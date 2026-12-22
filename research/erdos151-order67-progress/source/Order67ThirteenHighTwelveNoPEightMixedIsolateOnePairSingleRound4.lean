import Order67ThirteenHighTwelveNoPEightMixedIsolateOnePairCapRound4
/-! If the one-isolate profile has a pair, every active center has one leaf. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem EightMixedProbe.one_isolate_pair_named_leaf_unique_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hup : Bare G u p) (hI1 : (noPEightIsolates G H).card = 1)
    (hM2 : (noPEightPairMembers G H).card = 2) :
    noPMixedLeaves G H p = {u} := by
  let U := H.filter (fun x => spokes G H x = 8)
  let J := K.anchors
  let L := noPMixedLeaves G H p
  let M := noPEightPairMembers G H
  obtain ⟨_,hPositive,_⟩ := K.isolate_count_and_two_profile_round4 ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup
  have hJ6 : (J ∩ U).card = 6 := hPositive (by omega)
  have hU2 : (U \ J).card = 2 := by
    have hh := card_sdiff_add_card_inter U J
    rw [inter_comm U J] at hh
    change U.card = 8 at h8
    omega
  have huL : u ∈ L := mem_filter.mpr ⟨mem_filter.mpr ⟨huH,hu8⟩,flipBare hup⟩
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
  change L = {u}
  ext t
  constructor
  · intro ht
    have htU := (mem_filter.mp ht).1
    have hpt := (mem_filter.mp ht).2
    have htJ : t ∉ J := fun htJ => K.indep K.center_selected htJ hpt.1.ne hpt.1
    have htPair : t ∈ ({u,z} : Finset (Fin 67)) := hPair.symm ▸ mem_sdiff.mpr ⟨htU,htJ⟩
    simp only [mem_insert,mem_singleton] at htPair
    rcases htPair with he | he
    · exact mem_singleton.mpr he
    · subst t
      exact False.elim (Finset.disjoint_left.mp hDis ht hzM)
  · intro ht
    have he := mem_singleton.mp ht
    subst t
    exact huL
#print axioms EightMixedProbe.one_isolate_pair_named_leaf_unique_round4
end Erdos151.Order67
