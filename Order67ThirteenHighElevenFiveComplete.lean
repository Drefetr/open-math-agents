import Order67ThirteenHighElevenFiveNearTerminal
import Order67ThirteenHighElevenSixEights

/-! Five or more eight-spoke highs are impossible at independence eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)

open Classical in
theorem rank_eleven_five_eights_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (isolates G H).card = 5) : False := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (isolates G H).card by omega)
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  let C := (lows H).filter (Bare G u)
  have hC8 : C.card = 8 := hu8
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have huC : u ∉ C := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 huH
  have hEmpty : C ∩ H = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxC,hxH⟩ := mem_inter.mp hx
    exact (mem_sdiff.mp (mem_filter.mp hxC).1).2 hxH
  have hNoSafe : ¬ ∃ S : Finset (Fin 67), 14 ≤ S.card ∧ Safe G S :=
    fun ⟨S,hSize,hSafe⟩ => by have := c.no14 S hSafe; omega
  have hNotLocal := common_neighbor_eight_not_ordinary_local c.fourFree hC8 hC huC
    (fun x hx => (mem_filter.mp hx).2.1)
    (fun x _ => degree_le_thirteen_of_no_safe_fourteen c.fourFree hNoSafe x)
  obtain ⟨J,m,hJ,hLoc,hChain⟩ := exists_ordinary_local_after_enlargements hC
  have hm : m ≠ 0 := by
    intro he
    subst m
    cases hChain
    exact hNotLocal hLoc
  obtain ⟨hSize,hLost,_⟩ := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hEmpty,card_empty,zero_add] at hWidth
  have hCPart := card_sdiff_add_card_inter C J
  have hRet : (C ∩ J).card ≤ bareContacts G (J \ H) u := by
    apply card_le_card
    intro x hx
    obtain ⟨⟨hxL,hxu⟩,hxJ⟩ := (mem_inter.mp hx).imp_left mem_filter.mp
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxL).2⟩,hxu⟩
  exact rank_eleven_five_eights_no_near_terminal c hH hAlpha hMany hu hJ hLoc
    (by omega) (by omega) (by omega)

open Classical in
theorem rank_eleven_eight_spoke_highs_card_le_four
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11) :
    (isolates G H).card ≤ 4 := by
  have h5 := rank_eleven_eight_spoke_highs_card_le_five c hH hAlpha
  by_contra! h4
  exact rank_eleven_five_eights_impossible c hH hAlpha (by omega)

#print axioms rank_eleven_five_eights_impossible
#print axioms rank_eleven_eight_spoke_highs_card_le_four
end Erdos151.Order67
