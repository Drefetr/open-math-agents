import Order67ThirteenHighElevenLowIndependence
import Order67ThirteenHighElevenRawDeficit
import Order67ThirteenHighElevenIsolatedBudget

/-! The two eight-spoke highs have no ordinary high edges. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)

open Classical in
theorem rank_eleven_two_eights_high_isolation
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2) :
    ∀ u ∈ isolates G H, ∀ v ∈ H, ¬G.Adj u v := by
  intro u hu v hv huv
  let U := isolates G H
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  have hMiss : ∀ x ∈ (lows H).filter (Bare G u), ¬G.Adj v x := fun x hx hvx =>
    (mem_filter.mp hx).2.2 ⟨v,huv.symm,hvx⟩
  obtain ⟨J,hJ,hn,_,ht,hr⟩ := rank_eleven_two_or_more_eights_missed_high_terminal
    c hH hAlpha hTwo.ge huH hu8 hv huv.ne.symm hMiss
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hK : (J ∩ U).card ≤ 1 := by
    have hSub : J ∩ U ⊆ U.erase u := by
      intro x hx
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨fun h => huJ (h ▸ hxJ),hxU⟩
    have hh := card_le_card hSub
    rw [card_erase_of_mem hu,show U.card = 2 from hTwo] at hh
    exact hh
  have hLoc := ordinary_local_of_maximum_independent hJ (hn.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLoc hn
  have hMark := rank_eleven_marked_budget_with_shortages c hH hAlpha hJ huH huJ hFloor
  dsimp only at hMark
  rw [show (H.filter fun x => spokes G H x = 8).card = 2 from hTwo,hu8,if_pos rfl] at hMark
  change (J ∩ H.filter (fun x => spokes G H x = 8)).card ≤ 1 at hK
  have hRet := card_le_card (filter_subset_filter (Bare G u) (sdiff_subset : J \ H ⊆ J))
  change bareContacts G (J \ H) u ≤ bareContacts G J u at hRet
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hCap := rank_eleven_raw_deficit_cap (I := J) c hH hAlpha
  omega

#print axioms rank_eleven_two_eights_high_isolation
end Erdos151.Order67
