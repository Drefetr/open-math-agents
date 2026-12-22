import Order67ThirteenHighTwelveNoPSevenConeEarly

/-! An eleven-terminal leaves too little capacity for the seventh marked spoke. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_p_six_cone_eleven_width_round4
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hI11 : I.card = 11) (hW : (I ∩ H).card ≤ 5) (hR : 6 ≤ bareContacts G (I \ H) u) : (I ∩ H).card = 5 := by
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let T := I ∩ U
  let E := S \ T
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hTS : T ⊆ S := inter_subset_inter_left (show U ⊆ H from filter_subset _ _)
  have hk := card_le_card hTS
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hI hLocal hI11
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,huI⟩)
  have hCross := bareContacts_partition (G := G) (I := I) (H := H) u
  have hNeed : 78 ≤ ∑ x ∈ I, bareDegree G x := by omega
  have hCap := rank_twelve_no_p_large_eight_spoke_local_raw_bound ctx hH hAlpha hP hI huH hu8 huI hFloor
  change (∑ x ∈ I, bareDegree G x) + 74 + U.card + bareContacts G (I \ H) u ≤
    10 * I.card + 27 + 5 * S.card + T.card at hCap
  rw [show U.card = 6 from h6,hI11] at hCap
  change S.card ≤ 5 at hW
  have hS5 : S.card = 5 := by omega
  exact hS5

#print axioms rank_twelve_no_p_six_cone_eleven_width_round4
end Erdos151.Order67
