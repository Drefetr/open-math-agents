import Order67ThirteenHighTwelvePoolFifteen

/-! Actual low vertices missed by an independent eight-high support. -/
namespace Erdos151.Order67.Reservoir
open Finset SimpleGraph
open scoped Classical

theorem thirteen_high_eight_support_missed_lows_at_most_fifteen
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4)
    (hn : ∀ T, Safe G T → T.card ≤ 13) (ha : G.indepNum = 12)
    {H S : Finset (Fin 67)} (hH : H.card = 13) (hSH : S ⊆ H)
    (hI : G.IsIndepSet S) (hS8 : S.card = 8) :
    let lows := univ \ H
    let hit := lows.filter fun z => ∃ v ∈ S, G.Adj v z
    let missed := lows \ hit
    missed.card ≤ 15 ∧ 39 ≤ hit.card := by
  intro lows hit missed
  have hd : Disjoint S missed := disjoint_left.mpr (fun z hz hD =>
    (mem_sdiff.mp (mem_sdiff.mp hD).1).2 (hSH hz))
  have hx (v : Fin 67) (hv : v ∈ S) (z : Fin 67) (hz : z ∈ missed)
      (he : G.Adj v z) : False :=
    (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,v,hv,he⟩)
  have hBound := anticomplete_eight_pool_bound_fifteen hG hn ha.le hI hS8 hd hx
  have hLow : lows.card = 54 := by simp [lows,card_sdiff_of_subset (subset_univ H),hH]
  have hSplit : missed.card + hit.card = 54 := by
    change (lows \ hit).card + hit.card = 54
    rw [card_sdiff_of_subset (show hit ⊆ lows from filter_subset _ _)]
    have hh := card_le_card (show hit ⊆ lows from filter_subset _ _)
    omega
  exact ⟨hBound,by omega⟩

#print axioms thirteen_high_eight_support_missed_lows_at_most_fifteen
end Erdos151.Order67.Reservoir
