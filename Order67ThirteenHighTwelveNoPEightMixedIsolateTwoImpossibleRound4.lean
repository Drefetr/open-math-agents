import Order67ThirteenHighTwelveNoPEightMixedIsolateSinglesRound4
import Order67ThirteenHighTwelveNoPEightMixedBareExists
/-! There cannot be two bare-isolated eight-spoke highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_eight_at_most_one_isolate_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8) :
    (noPEightIsolates G H).card ≤ 1 := by
  obtain ⟨u,huH,hu8,p,hpH,hp8,hup⟩ := rank_twelve_no_p_eight_has_bare_mixed_edge ctx hH hAlpha hP h8
  obtain ⟨K⟩ := EightMixedProbe.exists_probe ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup.1
  obtain ⟨hLe,_,hProf⟩ := K.isolate_count_and_two_profile_round4 ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup
  by_contra hn
  have hI2 : (noPEightIsolates G H).card = 2 := by omega
  let U := H.filter (fun x => spokes G H x = 8)
  let X := H \ U
  let L := noPMixedLeaves G H
  let M := noPEightPairMembers G H
  have hX5 : X.card = 5 := by
    change (H \ U).card = 5
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),show U.card = 8 from h8,hH]
  have hSingle := K.two_isolates_all_centers_single_round4 ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hI2
  change ∀ q ∈ X, (L q).card = 1 at hSingle
  have hSum : (∑ q ∈ X, (L q).card) = 5 := by
    calc
      _ = ∑ _q ∈ X, (1 : Nat) := sum_congr rfl (fun q hq => hSingle q hq)
      _ = 5 := by simp [hX5]
  have hPartition := no_p_eight_spoke_high_partition ctx hH hAlpha hP
  change U.card = (∑ q ∈ X, (L q).card) + M.card + (noPEightIsolates G H).card at hPartition
  change U.card = 8 at h8
  have hM1 : M.card = 1 := by omega
  obtain ⟨x,hxM⟩ := card_pos.mp (by omega : 0 < M.card)
  obtain ⟨y,hyM,hxy⟩ := no_p_eight_pair_has_mate hxM
  obtain ⟨a,ha⟩ := card_eq_one.mp hM1
  change y ∈ M at hyM
  rw [ha] at hxM hyM
  have hxa := mem_singleton.mp hxM
  have hya := mem_singleton.mp hyM
  exact hxy.1.ne (hxa.trans hya.symm)
#print axioms rank_twelve_no_p_eight_at_most_one_isolate_round4
end Erdos151.Order67
