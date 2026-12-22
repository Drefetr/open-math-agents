import Order67ThirteenHighElevenFourNearTerminal
import Order67DominatingEightPrivate

/-! The local enlargement chain from an isolated eight-spoke hub has no
possible endpoint when there are exactly four hubs. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)

open Classical in
theorem rank_eleven_four_eights_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (isolates G H).card = 4) : False := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (isolates G H).card by omega)
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  let C := (lows H).filter (Bare G u)
  have hC8 : C.card = 8 := by
    simpa [C,bareContacts] using hu8
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have huC : u ∉ C := by
    intro huC
    have huLow := (mem_filter.mp huC).1
    exact (mem_sdiff.mp huLow).2 huH
  have hNoSafe : ¬ ∃ S : Finset (Fin 67), 14 ≤ S.card ∧ Safe G S := by
    rintro ⟨S,hS,hSafe⟩
    have h := c.no14 S hSafe
    omega
  have hNotLocal := common_neighbor_eight_not_ordinary_local c.fourFree hC8 hC huC
    (by
      intro x hx
      exact (mem_filter.mp hx).2.1)
    (by
      intro x _
      exact degree_le_thirteen_of_no_safe_fourteen c.fourFree hNoSafe x)
  obtain ⟨J,m,hJ,hLoc,hChain⟩ := exists_ordinary_local_after_enlargements hC
  have hm : m ≠ 0 := by
    intro hm0
    subst m
    cases hChain
    exact hNotLocal hLoc
  obtain ⟨hSize,hLost,_⟩ := enlargement_chain_bounds hChain
  have hJSize : J.card = 8 + m := by simpa [hC8] using hSize
  have hWidth0 := enlargement_chain_high_count (H := H) hChain
  have hCdisj : C ∩ H = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hx).1).1).2 (mem_inter.mp hx).2
  rw [hCdisj,card_empty,zero_add] at hWidth0
  have hWidth : (J ∩ H).card ≤ 2 * m := by omega
  have hRetC : (C ∩ J).card ≤ bareContacts G (J \ H) u := by
    apply card_le_card
    intro x hx
    obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
    obtain ⟨hxLow,hxBare⟩ := mem_filter.mp hxC
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxLow).2⟩,hxBare⟩
  have hRet : 8 ≤ bareContacts G (J \ H) u + m := by
    have hPart := card_sdiff_add_card_inter C J
    omega
  have hRetReq : 16 ≤ J.card + bareContacts G (J \ H) u := by
    rw [hJSize]
    omega
  have hWidthReq : (J ∩ H).card + 16 ≤ 2 * J.card := by
    rw [hJSize]
    omega
  exact rank_eleven_four_eights_no_near_terminal c hH hAlpha hMany hu
    hJ hLoc (by rw [hJSize]; omega) hRetReq hWidthReq

#print axioms rank_eleven_four_eights_impossible

end Erdos151.Order67
