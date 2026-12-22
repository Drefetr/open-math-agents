import Order67ThirteenHighElevenTwoIsolation

/-! An eight-spoke root with at most two hubs has no narrow maximum terminal. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_small_eights_no_narrow_maximum
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSmall : (isolates G H).card ≤ 2) (hu : u ∈ isolates G H)
    (hJ : G.IsIndepSet J) (hn : J.card = 11) (ht : (J ∩ H).card ≤ 5)
    (hr : 6 ≤ bareContacts G (J \ H) u) : False := by
  let U := isolates G H
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hK : (J ∩ U).card ≤ U.card - 1 := by
    have hSub : J ∩ U ⊆ U.erase u := by
      intro x hx
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨fun h => huJ (h ▸ hxJ),hxU⟩
    have hh := card_le_card hSub
    rwa [card_erase_of_mem hu] at hh
  have hLoc := ordinary_local_of_maximum_independent hJ (hn.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLoc hn
  have hMark := rank_eleven_marked_budget_with_shortages c hH hAlpha hJ huH huJ hFloor
  change 74 + U.card + bareContacts G (J \ H) u + (∑ x ∈ J ∩ H, (7 - spokes G H x)) + _ + _ ≤
    5 * J.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (J ∩ U).card at hMark
  rw [if_pos hu8] at hMark
  change U.card ≤ 2 at hSmall
  have hRet := card_le_card (filter_subset_filter (Bare G u) (sdiff_subset : J \ H ⊆ J))
  change bareContacts G (J \ H) u ≤ bareContacts G J u at hRet
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hCap := rank_eleven_raw_deficit_cap (I := J) c hH hAlpha
  omega

#print axioms rank_eleven_small_eights_no_narrow_maximum
end Erdos151.Order67
