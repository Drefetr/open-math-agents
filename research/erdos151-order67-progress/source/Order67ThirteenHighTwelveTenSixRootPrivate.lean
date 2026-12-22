import Order67ThirteenHighTwelveTwoMarkPrivateLowPool
import Order67ThirteenHighTwelveAfterIsolationTenSixCrossing

/-! Saturated selected lows are actual singleton-high private lows. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open RankTwelveCrossing (flipBare)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

theorem selected_lows_private_of_retained_full
    {x : Fin 67} (e : LocalEndpoint.Endpoint G H I) (hxH : x ∈ H)
    (hRet : e.retainedLow x = (e.J \ H).card)
    (hOnly : ∀ l ∈ e.J \ H, ∀ y ∈ H, Bare G l y → y = x) :
    (e.J \ H) ⊆ privateHighLows G H x := by
  let L := e.J \ H
  change e.retainedLow x = L.card at hRet
  have hAll : ∀ l ∈ L, Bare G x l := by
    have he : L.filter (Bare G x) = L := eq_of_subset_of_card_le (filter_subset _ _) (by
      change L.card ≤ e.retainedLow x
      omega)
    intro l hl
    exact (mem_filter.mp (he.symm ▸ hl)).2
  intro l hl
  have hRow : H.filter (Bare G l) = {x} := by
    ext y
    simp only [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hyH,hly⟩
      exact hOnly l hl y hyH hly
    · intro he
      subst y
      exact ⟨hxH,flipBare (hAll l hl)⟩
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hl).2⟩,hRow⟩

theorem ten_six_root_four_private_lows
    {x : Fin 67} (e : LocalEndpoint.Endpoint G H (bareRow G x)) (hxH : x ∈ H)
    (hn : e.J.card = 12) (hw : e.width = 8) (hRet : e.retainedLow x = 4)
    (hOnly : ∀ l ∈ e.J \ H, ∀ y ∈ H, Bare G l y → y = x) :
    4 ≤ (privateHighLows G H x).card := by
  have hL : (e.J \ H).card = 4 := by
    have hh := card_sdiff_add_card_inter e.J H
    change (e.J \ H).card + e.width = e.J.card at hh
    omega
  have hh := card_le_card (selected_lows_private_of_retained_full e hxH (by omega) hOnly)
  omega

#print axioms selected_lows_private_of_retained_full
#print axioms ten_six_root_four_private_lows
end Erdos151.Order67.AfterIsolation
