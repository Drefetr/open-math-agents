import Order67ThirteenHighTwelveThreeMarksMixedTwoRegularIncidence
import Order67ThirteenHighTwelvePhysicalMaskRules

/-! A selected six-spoke vertex consumes the last unit in an eight-high terminal. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ElevenHighThirteen (spokes)
open RankTwelveCrossing (flipBare)
open scoped Classical

theorem six_spoke_in_twelve_support_forces_four_private {G : SimpleGraph (Fin 67)}
    {H I : Finset (Fin 67)} (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (e : Endpoint G H I) (hn : e.J.card = 12) (hw : e.width = 8) (hk : e.markCount = 3)
    {x y : Fin 67} (hx : x ∈ H) (hr : e.retainedLow x = 4)
    (hy : y ∈ e.J ∩ H) (h6 : spokes G H y = 6) :
    e.lowExcess = 0 ∧ 4 ≤ (highBarePrivateFiber G H x).card := by
  let L := e.J \ H
  have hCount := card_sdiff_add_card_inter e.J H
  change L.card + e.width = e.J.card at hCount
  have hFour : L.card = 4 := by omega
  have hAll : L.filter (Bare G x) = L := eq_of_subset_of_card_le (filter_subset _ _) (by
    change L.card ≤ e.retainedLow x
    omega)
  have hBare (l : Fin 67) (hl : l ∈ L) : Bare G x l := (mem_filter.mp (hAll.symm ▸ hl)).2
  have hOne (l : Fin 67) (hl : l ∈ L) : 1 ≤ bareContacts G H l :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,flipBare (hBare l hl)⟩⟩
  have hD := single_le_sum (f := fun z => 7-spokes G H z) (fun _ _ => Nat.zero_le _) hy
  change 7-spokes G H y ≤ e.deficit at hD
  have hBal := e.exact_balance ctx hH
  change _ + (∑ l ∈ L, bareContacts G H l) + _ + e.lowExcess + _ + e.deficit =
    5*e.J.card+26+e.markCount at hBal
  have hEff := e.floor_le ctx
  have hf : e.floor = 84 := by simp [Endpoint.floor,hn]
  have hSum := sum_le_sum hOne
  have hConst : (∑ _l ∈ L, (1 : ℕ)) = 4 := by simp [hFour]
  have heq : (∑ _l ∈ L, (1 : ℕ)) = ∑ l ∈ L, bareContacts G H l := by omega
  have hEach := (sum_eq_sum_iff_of_le hOne).mp heq
  refine ⟨by omega,hFour.ge.trans (card_le_card ?_)⟩
  intro l hlL
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hlL).2⟩,hBare l hlL,?_⟩
  intro z hz hzl
  by_contra hne
  have hPair : ({z,x} : Finset (Fin 67)) ⊆ H.filter (Bare G l) :=
    insert_subset (mem_filter.mpr ⟨hz,flipBare hzl⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hx,flipBare (hBare l hlL)⟩))
  have hTwo : 2 ≤ bareContacts G H l := by simpa [bareContacts,hne] using card_le_card hPair
  have := hEach l hlL
  omega

#print axioms six_spoke_in_twelve_support_forces_four_private
end Erdos151.Order67.AfterIsolation
