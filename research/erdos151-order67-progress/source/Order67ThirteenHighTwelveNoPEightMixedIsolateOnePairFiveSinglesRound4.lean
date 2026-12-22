import Order67ThirteenHighTwelveNoPEightMixedIsolateOnePairSingleRound4
/-! A single isolate and a single pair force five one-leaf centers. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem no_p_eight_one_isolate_one_pair_five_singles_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hI1 : (noPEightIsolates G H).card = 1) (hM2 : (noPEightPairMembers G H).card = 2) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    ∀ q ∈ X, (noPMixedLeaves G H q).card = 1 := by
  intro U X
  let L := noPMixedLeaves G H
  have hX5 : X.card = 5 := by
    change (H \ U).card = 5
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),show U.card = 8 from h8,hH]
  have hCap (q : Fin 67) (hqX : q ∈ X) : (L q).card ≤ 1 := by
    by_cases hh : (L q).Nonempty
    · obtain ⟨u,hu⟩ := hh
      have huU := (mem_filter.mp hu).1
      have huH := (mem_filter.mp huU).1
      have hu8 := (mem_filter.mp huU).2
      have hqu := (mem_filter.mp hu).2
      have hqH := (mem_sdiff.mp hqX).1
      have hq8 : spokes G H q ≠ 8 := fun he => (mem_sdiff.mp hqX).2 (mem_filter.mpr ⟨hqH,he⟩)
      obtain ⟨K⟩ := EightMixedProbe.exists_probe ctx hH hAlpha hP h8 huH hu8 hqH hq8 (flipBare hqu).1
      have hs := K.one_isolate_pair_named_leaf_unique_round4 ctx hH hAlpha hP h8 huH hu8 hqH hq8 (flipBare hqu) hI1 hM2
      change L q = {u} at hs
      rw [hs,card_singleton]
    · have he : L q = ∅ := not_nonempty_iff_eq_empty.mp hh
      rw [he,card_empty]
      omega
  have hPartition := no_p_eight_spoke_high_partition ctx hH hAlpha hP
  change U.card = (∑ q ∈ X, (L q).card) + (noPEightPairMembers G H).card + (noPEightIsolates G H).card at hPartition
  change U.card = 8 at h8
  have hSum : (∑ q ∈ X, (L q).card) = ∑ _q ∈ X, (1 : Nat) := by
    simp only [sum_const,smul_eq_mul,mul_one]
    omega
  exact (sum_eq_sum_iff_of_le hCap).mp hSum
#print axioms no_p_eight_one_isolate_one_pair_five_singles_round4
end Erdos151.Order67
