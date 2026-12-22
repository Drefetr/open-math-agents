import Order67ThirteenHighTwelveNarrowMarkedIncidence
import Order67ThirteenHighTwelveRegularRootPrivateLowFiber

namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem narrow_near_marked_four_private_lows {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12) (h : Conclusion G H)
    {u : Fin 67} (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hI : G.IsIndepSet I) (hn : 9 ≤ I.card) (hw : (I ∩ H).card + 17 ≤ 2*I.card)
    (hr : 16 ≤ I.card + bareContacts G (I \ H) u) :
    ∃ e : Endpoint G H I, e.marks.card = 3 ∧ e.J.card = 12 ∧ e.width = 7 ∧ e.markCount = 2 ∧
      ((e.J \ H) ∩ highBarePrivateFiber G H u).card = 4 ∧
      (∀ z ∈ (e.J ∩ H) \ e.marks, bareDegree G z = 9 ∧ spokes G H z = 7) ∧
      (∀ l ∈ e.J \ H, bareDegree G l = 5) ∧
      ∃ l ∈ e.J \ H, ∀ y ∈ H, ¬ Bare G y l := by
  obtain ⟨e,hm,hn12,hw7,hk,hRet,hd,_,hRaw⟩ := narrow_near_marked_endpoint ctx hH ha h huH hu8 hI hn hw hr
  obtain ⟨hL,hS,hOther⟩ := narrow_marked_endpoint_incidence ctx hH h huH hu8 e hn12 hw7 hk hRet hd hRaw
  let L := e.J \ H
  let C := L.filter (Bare G u)
  have uniqueOwner (l : Fin 67) (hl : l ∈ L) (y : Fin 67) (hy : y ∈ H) (hyl : Bare G y l) : y = u := by
    by_contra hne
    have hyJ : y ∉ e.J := fun hyJ => e.independent hyJ (mem_sdiff.mp hl).1 hyl.1.ne hyl.1
    have hZero := (hOther y (mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨hy,hyJ⟩⟩)).2
    have hPos : 0 < e.retainedLow y := card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,hyl⟩⟩
    omega
  have heq : L ∩ highBarePrivateFiber G H u = C := by
    ext l
    constructor
    · intro hl
      obtain ⟨hlL,hlP⟩ := mem_inter.mp hl
      exact mem_filter.mpr ⟨hlL,(mem_filter.mp hlP).2.1⟩
    · intro hl
      obtain ⟨hlL,hlU⟩ := mem_filter.mp hl
      exact mem_inter.mpr ⟨hlL,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hlL).2⟩,hlU,uniqueOwner l hlL⟩⟩
  have hC : C.card = 4 := hRet
  have hPart := card_sdiff_add_card_inter e.J H
  change L.card + e.width = e.J.card at hPart
  have hOne : (L \ C).card = 1 := by
    have hSub : C ⊆ L := filter_subset _ _
    rw [card_sdiff_of_subset hSub,hC,show L.card = 5 by omega]
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (L \ C).card by omega)
  obtain ⟨hlL,hlC⟩ := mem_sdiff.mp hl
  refine ⟨e,hm,hn12,hw7,hk,heq ▸ hC,hS,hL,l,hlL,?_⟩
  intro y hy hyl
  have he := uniqueOwner l hlL y hy hyl
  exact hlC (mem_filter.mpr ⟨hlL,he ▸ hyl⟩)

#print axioms narrow_near_marked_four_private_lows
end Erdos151.Order67.AfterIsolation
