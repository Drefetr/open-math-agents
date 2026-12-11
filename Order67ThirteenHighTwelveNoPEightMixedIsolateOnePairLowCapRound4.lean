import Order67ThirteenHighTwelveNoPEightMixedIsolateOnePairSaturatedRound4
import Order67ThirteenHighTwelveNoPEightMixedIsolateOnePairFiveStarCountRound4
/-! In the five-single profile, every low has at most two leaf contacts. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem no_p_eight_one_isolate_pair_low_leaf_cap_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hI1 : (noPEightIsolates G H).card = 1) (hM2 : (noPEightPairMembers G H).card = 2) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    let F := noPMixedLeaves G H
    let L := X.biUnion F
    ∀ l ∉ H, bareContacts G L l ≤ 2 := by
  intro U X F L l hlH
  have hX5 : X.card = 5 := by
    change (H \ U).card = 5
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),show U.card = 8 from h8,hH]
  have hSingle := no_p_eight_one_isolate_one_pair_five_singles_round4 ctx hH hAlpha hP h8 hI1 hM2
  have hLH : L ⊆ H := by
    intro t ht
    obtain ⟨p,hp,ht⟩ := mem_biUnion.mp ht
    exact (mem_filter.mp (mem_filter.mp ht).1).1
  have hDis (p : Fin 67) (hp : p ∈ X) (q : Fin 67) (hq : q ∈ X) (hpq : p ≠ q) :
      Disjoint (F p) (F q) :=
    no_p_mixed_leaves_disjoint ctx hH hAlpha hP (mem_sdiff.mp hp).1 (mem_sdiff.mp hq).1 hpq
  have hBound (p : Fin 67) (hpX : p ∈ X) : bareContacts G (L \ F p) l ≤ 2 := by
    have hp1 : (F p).card = 1 := hSingle p hpX
    obtain ⟨u,huF⟩ := card_pos.mp (by omega : 0 < (F p).card)
    have huU := (mem_filter.mp huF).1
    have hup := flipBare (mem_filter.mp huF).2
    have hpH := (mem_sdiff.mp hpX).1
    have hp8 : spokes G H p ≠ 8 := fun he => (mem_sdiff.mp hpX).2 (mem_filter.mpr ⟨hpH,he⟩)
    obtain ⟨K⟩ := EightMixedProbe.exists_probe ctx hH hAlpha hP h8
      (mem_filter.mp huU).1 (mem_filter.mp huU).2 hpH hp8 hup.1
    have hSat := K.one_isolate_pair_saturated_round4 ctx hH hAlpha hP h8
      (mem_filter.mp huU).1 (mem_filter.mp huU).2 hpH hp8 hup hI1 hM2
    have hSelected : L \ F p ⊆ K.anchors ∩ H := by
      intro t ht
      have htL := (mem_sdiff.mp ht).1
      have htNot := (mem_sdiff.mp ht).2
      obtain ⟨q,hqX,htF⟩ := mem_biUnion.mp htL
      have hqp : q ≠ p := fun he => htNot (he ▸ htF)
      exact mem_inter.mpr ⟨hSat.2.2.1 q hqX hqp htF,hLH htL⟩
    have hh := card_le_card (filter_subset_filter (Bare G l) hSelected)
    change bareContacts G (L \ F p) l ≤ bareContacts G (K.anchors ∩ H) l at hh
    have hc := hSat.2.2.2.2 l hlH
    omega
  exact rank_twelve_no_p_eight_mixed_five_star_count_round4 hX5 rfl hDis hBound
#print axioms no_p_eight_one_isolate_pair_low_leaf_cap_round4
end Erdos151.Order67
