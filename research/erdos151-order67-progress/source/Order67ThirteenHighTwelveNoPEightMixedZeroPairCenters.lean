import Order67ThirteenHighTwelveNoPEightMixedCenterCounts

/-! With no pairs or isolates, eight leaves are spread over five centers of capacity two. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_eight_zero_pair_centers {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hI0 : (noPEightIsolates G H).card = 0) (hM0 : (noPEightPairMembers G H).card = 0) :
    let U := H.filter fun x => spokes G H x = 8
    let X := H \ U
    let L := noPMixedLeaves G H
    let Z := X.filter fun p => (L p).card = 0
    let S := X.filter fun p => (L p).card = 1
    let D := X.filter fun p => (L p).card = 2
    (Z.card = 1 ∧ S.card = 0 ∧ D.card = 4) ∨ (Z.card = 0 ∧ S.card = 2 ∧ D.card = 3) := by
  intro U X L Z S D
  have hX5 : X.card = 5 := by
    change (H \ U).card = 5
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),hH,show U.card = 8 from h8]
  have hCount := no_p_eight_spoke_high_partition ctx hH hAlpha hP
  change U.card = (∑ x ∈ X, (L x).card) + _ + _ at hCount
  have hU8 : U.card = 8 := h8
  have hSum : (∑ x ∈ X, (L x).card) = 8 := by omega
  have hb (p : Fin 67) (hp : p ∈ X) : (L p).card ≤ 2 :=
    rank_twelve_no_p_eight_center_bound ctx hH hAlpha hP h8 hp
  obtain ⟨h1,h2⟩ := rank_twelve_eight_leaf_count_by_fiber hb
  change X.card = Z.card + S.card + D.card at h1
  change (∑ x ∈ X, (L x).card) = S.card + 2 * D.card at h2
  omega

#print axioms rank_twelve_no_p_eight_zero_pair_centers
end Erdos151.Order67
