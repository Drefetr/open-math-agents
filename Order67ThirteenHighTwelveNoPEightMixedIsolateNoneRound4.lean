import Order67ThirteenHighTwelveNoPEightMixedIsolateTwoImpossibleRound4
import Order67ThirteenHighTwelveNoPEightMixedIsolateOnePairImpossibleRound4
import Order67ThirteenHighTwelveNoPEightMixedIsolateOneNoPairInactiveImpossibleRound4
import Order67ThirteenHighTwelveNoPEightMixedIsolateOneNoPairAllActiveImpossibleRound4
/-! No eight-spoke high is isolated from bare edges among the highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem no_p_eight_one_isolate_impossible_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hI1 : (noPEightIsolates G H).card = 1) : False := by
  obtain ⟨u,huH,hu8,p,hpH,hp8,hup⟩ := rank_twelve_no_p_eight_has_bare_mixed_edge ctx hH hAlpha hP h8
  obtain ⟨K⟩ := EightMixedProbe.exists_probe ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup.1
  have hMle := K.one_isolate_pair_cap_round4 ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hI1
  by_cases hM2 : (noPEightPairMembers G H).card = 2
  · exact no_p_eight_one_isolate_one_pair_impossible_round4 ctx hH hAlpha hP h8 hI1 hM2
  have hM0 : (noPEightPairMembers G H).card = 0 := by
    by_contra hn
    have hM1 : (noPEightPairMembers G H).card = 1 := by omega
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (noPEightPairMembers G H).card)
    obtain ⟨y,hy,hxy⟩ := no_p_eight_pair_has_mate hx
    obtain ⟨a,ha⟩ := card_eq_one.mp hM1
    rw [ha] at hx hy
    exact hxy.1.ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
  let U := H.filter (fun x => spokes G H x = 8)
  let X := H \ U
  let F := noPMixedLeaves G H
  let Z := X.filter (fun p => (F p).card = 0)
  have hProf := no_p_eight_one_isolate_no_pair_profiles_round4 ctx hH hAlpha hP h8 hI1 hM0
  change X.card = 5 ∧ Z.card ≤ 1 ∧ _ at hProf
  have hZcases : Z.card = 0 ∨ Z.card = 1 := by omega
  rcases hZcases with hZ0 | hZ1
  · exact no_p_eight_one_isolate_no_pair_all_active_impossible_round4 ctx hH hAlpha hP h8 hI1 hM0 hZ0
  · exact no_p_eight_one_isolate_no_pair_inactive_impossible_round4 ctx hH hAlpha hP h8 hI1 hM0 hZ1

open Classical in
theorem rank_twelve_no_p_eight_no_isolates_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8) :
    (noPEightIsolates G H).card = 0 := by
  have hLe := rank_twelve_no_p_eight_at_most_one_isolate_round4 ctx hH hAlpha hP h8
  have hNo : (noPEightIsolates G H).card ≠ 1 := fun h =>
    no_p_eight_one_isolate_impossible_round4 ctx hH hAlpha hP h8 h
  omega
#print axioms no_p_eight_one_isolate_impossible_round4
#print axioms rank_twelve_no_p_eight_no_isolates_round4
end Erdos151.Order67
