import Order67ThirteenHighTwelveLocalEndpointBudget
import Order67ThirteenHighTwelveRegularRootPrivateLowFiber

/-! A saturated two-mark eleven endpoint gives five actual private root lows. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ElevenHighThirteen (lows)
open RankTwelveCrossing (flipBare)
open scoped Classical

theorem two_mark_eleven_saturated_five_private
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (e : Endpoint G H I) (hu : u ∈ H) (hn : e.J.card = 11)
    (hw : e.width = 6) (hk : e.markCount ≤ 2)
    (hr : 5 ≤ e.retainedLow u) (hd : 4 ≤ e.deficit) :
    5 ≤ (highBarePrivateFiber G H u).card := by
  let L := e.J \ H
  have hPart := card_sdiff_add_card_inter e.J H
  change L.card + e.width = e.J.card at hPart
  have hL : L.card = 5 := by omega
  have hAll : L.filter (Bare G u) = L := eq_of_subset_of_card_le (filter_subset _ _) (by
    change L.card ≤ e.retainedLow u
    omega)
  have hB (l : Fin 67) (hl : l ∈ L) : Bare G u l := (mem_filter.mp (hAll.symm ▸ hl)).2
  have hOne (l : Fin 67) (hl : l ∈ L) : 1 ≤ bareContacts G H l :=
    card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,flipBare (hB l hl)⟩⟩
  have hBal := e.exact_balance ctx hH
  change _ + (∑ l ∈ L, bareContacts G H l) + _ + e.lowExcess + _ + e.deficit =
    5*e.J.card+26+e.markCount at hBal
  have hEff := e.floor_le ctx
  have hf : e.floor = 74 := by simp [Endpoint.floor,hn]
  have heq : (∑ _l ∈ L, (1 : ℕ)) = ∑ l ∈ L, bareContacts G H l := by
    have hsum := sum_le_sum hOne
    rw [sum_const,smul_eq_mul,mul_one] at hsum ⊢
    omega
  have hSingle := (sum_eq_sum_iff_of_le hOne).mp heq
  apply hL.ge.trans
  apply card_le_card
  intro l hlL
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hlL).2⟩,hB l hlL,?_⟩
  intro y hy hyb
  by_contra hne
  have hPair : ({y,u} : Finset (Fin 67)) ⊆ H.filter (Bare G l) :=
    insert_subset (mem_filter.mpr ⟨hy,flipBare hyb⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hu,flipBare (hB l hlL)⟩))
  have hTwo : 2 ≤ bareContacts G H l := by simpa [bareContacts,hne] using card_le_card hPair
  have he := hSingle l hlL
  omega

#print axioms two_mark_eleven_saturated_five_private
end Erdos151.Order67.AfterIsolation
