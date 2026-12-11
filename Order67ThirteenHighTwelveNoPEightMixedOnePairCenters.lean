import Order67ThirteenHighTwelveNoPEightMixedCenterCounts

/-! In the single-pair profile, the inactive center is unique. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_p_eight_one_pair_centers {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hI0 : (noPEightIsolates G H).card = 0) (hM2 : (noPEightPairMembers G H).card = 2) :
    let U := H.filter fun x => spokes G H x = 8
    let X := H \ U
    let L := noPMixedLeaves G H
    ∃ z ∈ X, X.filter (fun p => (L p).card = 0) = {z} ∧
      (X.filter fun p => (L p).card = 1).card = 2 ∧ (X.filter fun p => (L p).card = 2).card = 2 ∧
      bareDegree G z = 9 ∧ spokes G H z = 7 := by
  intro U X L
  have hX5 : X.card = 5 := by
    change (H \ U).card = 5
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),hH,show U.card = 8 from h8]
  have hCount := no_p_eight_spoke_high_partition ctx hH hAlpha hP
  change U.card = (∑ x ∈ X, (L x).card) + _ + _ at hCount
  have hU8 : U.card = 8 := h8
  have hSum : (∑ x ∈ X, (L x).card) = 6 := by omega
  have hBound (p : Fin 67) (hp : p ∈ X) : (L p).card ≤ 2 := by
    exact rank_twelve_no_p_eight_center_bound ctx hH hAlpha hP h8 hp
  have hDouble : ∃ p ∈ X, (L p).card = 2 := by
    by_contra! hn
    have hb := sum_le_sum (s := X) (f := fun p => (L p).card) (g := fun _ => 1)
      (fun p hp => by have h := hBound p hp; have hh := hn p hp; omega)
    rw [sum_const,smul_eq_mul,hX5] at hb
    omega
  obtain ⟨p,hp,hp2⟩ := hDouble
  obtain ⟨u,hu⟩ := card_pos.mp (by rw [hp2]; decide : 0 < (L p).card)
  obtain ⟨K⟩ := rank_twelve_no_p_eight_probe_at_leaf ctx hH hAlpha hP h8 hp hu
  obtain ⟨huU,hpu⟩ := mem_filter.mp hu
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hp
  have hp8 : spokes G H p ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
  obtain ⟨hFive,_,_,hRow,z,hz,hz0,hT,hzB,hzC⟩ :=
    K.one_pair_double_constraints ctx hH hAlpha hP h8 huH hu8 hpH hp8 (flipBare hpu) hM2 hp2
  have hzX := mem_of_mem_erase hz
  have hZ : X.filter (fun q => (L q).card = 0) = {z} := by
    ext q
    rw [mem_filter,mem_singleton]
    exact ⟨fun ⟨hq,hq0⟩ => K.one_pair_double_no_other_inactive huH hu8 (flipBare hpu) hFive hRow hT q hq hq0,
      fun h => h.symm ▸ ⟨hzX,hz0⟩⟩
  have hCounts := rank_twelve_eight_leaf_count_by_fiber hBound
  dsimp only at hCounts
  rw [hZ,card_singleton,hX5,hSum] at hCounts
  exact ⟨z,hzX,hZ,by omega,by omega,hzB,hzC⟩

#print axioms rank_twelve_no_p_eight_one_pair_centers
end Erdos151.Order67
