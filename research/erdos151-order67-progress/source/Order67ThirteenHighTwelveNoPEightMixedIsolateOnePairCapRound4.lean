import Order67ThirteenHighTwelveNoPEightMixedIsolateTwoProfileRound4
/-! One isolate leaves room for at most one pair of marked highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem EightMixedProbe.one_isolate_pair_cap_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hup : Bare G u p) (hI1 : (noPEightIsolates G H).card = 1) :
    (noPEightPairMembers G H).card ≤ 2 := by
  let U := H.filter (fun x => spokes G H x = 8)
  let J := K.anchors
  let M := noPEightPairMembers G H
  obtain ⟨_,hPositive,_⟩ := K.isolate_count_and_two_profile_round4 ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup
  have hJ6 : (J ∩ U).card = 6 := hPositive (by omega)
  have hU2 : (U \ J).card = 2 := by
    have hh := card_sdiff_add_card_inter U J
    rw [inter_comm U J] at hh
    change U.card = 8 at h8
    omega
  have huL : u ∈ noPMixedLeaves G H p := mem_filter.mpr ⟨mem_filter.mpr ⟨huH,hu8⟩,flipBare hup⟩
  have huNotM : u ∉ M := fun huM =>
    Finset.disjoint_left.mp (no_p_mixed_leaf_set_disjoint_pairs ctx hH hAlpha hP hpH hp8) huL huM
  have hOmit : (M \ J).card ≤ 1 := by
    have hSub : insert u (M \ J) ⊆ U \ J := by
      intro x hx
      rcases mem_insert.mp hx with he | hx
      · subst x; exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨huH,hu8⟩,K.root_omitted⟩
      · exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hx).1).1,(mem_sdiff.mp hx).2⟩
    have huNot : u ∉ M \ J := fun hu => huNotM (mem_sdiff.mp hu).1
    have hh := card_le_card hSub
    rw [card_insert_of_notMem huNot] at hh
    omega
  let f : Fin 67 → Fin 67 := fun x => if hx : x ∈ M then Classical.choose (no_p_eight_pair_has_mate hx) else x
  have hf (x : Fin 67) (hx : x ∈ M) : f x ∈ M ∧ Bare G x (f x) := by
    simp only [f,dif_pos hx]
    exact Classical.choose_spec (no_p_eight_pair_has_mate hx)
  have hMaps : ∀ x ∈ J ∩ M, f x ∈ M \ J := by
    intro x hx
    have hxJ := (mem_inter.mp hx).1
    have hxM := (mem_inter.mp hx).2
    have hh := hf x hxM
    exact mem_sdiff.mpr ⟨hh.1,fun hfJ => K.indep hxJ hfJ hh.2.1.ne hh.2.1⟩
  have hInj : Set.InjOn f ↑(J ∩ M) := by
    intro a ha b hb he
    have haM := (mem_inter.mp ha).2
    have hbM := (mem_inter.mp hb).2
    have hfa := hf a haM
    have hfb := hf b hbM
    have hfaU := (mem_filter.mp hfa.1).1
    have hfaH := (mem_filter.mp hfaU).1
    have hfa8 := (mem_filter.mp hfaU).2
    have haH := (mem_filter.mp (mem_filter.mp haM).1).1
    have hbH := (mem_filter.mp (mem_filter.mp hbM).1).1
    apply rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique ctx hH hAlpha hP hfaH hfa8 haH hbH (flipBare hfa.2)
    rw [he]
    exact (flipBare hfb.2).1
  change M.card ≤ 2
  have hSelected := card_le_card_of_injOn f hMaps hInj
  have hSplit := card_sdiff_add_card_inter M J
  rw [inter_comm M J] at hSplit
  omega
#print axioms EightMixedProbe.one_isolate_pair_cap_round4
end Erdos151.Order67
