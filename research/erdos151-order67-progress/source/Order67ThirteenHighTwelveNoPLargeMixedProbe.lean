import Order67ThirteenHighTwelveNoPLargeConeBudget

/-! A mixed cone with at least nine eight-spoke highs has a unique exterior anchor. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_no_p_large_mixed_probe
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hCount : 9 ≤ (H.filter fun x => spokes G H x = 8).card)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (hv8 : spokes G H v ≠ 8)
    (huv : G.Adj u v) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 12 ∧ (J ∩ H).card = 7 ∧
      J ∩ X = {v} ∧ (J ∩ U).card = 6 ∧ bareContacts G (J \ H) u = 5 ∧ u ∉ J ∧
      U.card + 2 + (7 - spokes G H v) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - if y ∈ U then 1 else 0)) ≤ 12 := by
  intro U X
  have hBig : 8 ≤ U.card := Nat.le_trans (by decide : 8 ≤ 9) hCount
  have hUV (l : Fin 67) (hl : l ∈ (lows H).filter (Bare G u)) : ¬ G.Adj v l :=
    fun h => (mem_filter.mp hl).2.2 ⟨v,huv.symm,h⟩
  obtain ⟨J,hJ,hJ12,_,hvJ,hJ7,hRet⟩ := rank_twelve_no_p_large_cone_terminal ctx hH hAlpha hP hBig huH hu8 hvH hUV
  let S := J ∩ H
  let Y := (H \ J).erase u
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let q (y : Fin 67) := 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  have hBudget := rank_twelve_no_p_large_cone_terminal_budget ctx hH hAlpha hP huH hu8 hJ hJ12 hRet
  change U.card + 2 + δ + bareRemainingExcess G H J u + (∑ y ∈ Y, q y) ≤ 2 * (J ∩ U).card at hBudget
  change 9 ≤ U.card at hCount
  have hUH : U ⊆ H := filter_subset _ _
  have hVS : v ∈ S := mem_inter.mpr ⟨hvJ,hvH⟩
  have hvU : v ∉ U := fun h => hv8 (mem_filter.mp h).2
  have hSub : insert v (J ∩ U) ⊆ S :=
    insert_subset hVS (inter_subset_inter_left hUH)
  have hNoV : v ∉ J ∩ U := fun h => hvU (mem_inter.mp h).2
  have hC := card_le_card hSub
  rw [card_insert_of_notMem hNoV,show S.card = 7 from hJ7] at hC
  have hK6 : (J ∩ U).card = 6 := by omega
  have hSshape : insert v (J ∩ U) = S :=
    eq_of_subset_of_card_le hSub (by rw [card_insert_of_notMem hNoV,hK6,show S.card = 7 from hJ7])
  have hX : J ∩ X = {v} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxJ,hxX⟩ := mem_inter.mp hx
      have hxS : x ∈ S := mem_inter.mpr ⟨hxJ,(mem_sdiff.mp hxX).1⟩
      exact mem_singleton.mpr ((mem_insert.mp (hSshape.symm ▸ hxS)).resolve_right
        (fun h => (mem_sdiff.mp hxX).2 (mem_inter.mp h).2))
    · intro hx
      rcases mem_singleton.mp hx with rfl
      exact mem_inter.mpr ⟨hvJ,mem_sdiff.mpr ⟨hvH,hvU⟩⟩
  have hvDef := single_le_sum (s := S) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _) hVS
  change 7 - spokes G H v ≤ δ at hvDef
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  refine ⟨J,hJ,hJ12,hJ7,hX,hK6,hRet,huJ,?_⟩
  change U.card + 2 + (7 - spokes G H v) + bareRemainingExcess G H J u + (∑ y ∈ Y, q y) ≤ 12
  omega

#print axioms rank_twelve_no_p_large_mixed_probe
end Erdos151.Order67
