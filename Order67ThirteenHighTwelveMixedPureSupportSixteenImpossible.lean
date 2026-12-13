import Order67ThirteenHighTwelveOneRealizedRowAtLeastSixteen
import Order67ThirteenHighTwelveThreeMarksMixedPrivateLows
import Order67ThirteenHighTwelvePoolFifteen

/-! A mixed three-mark endpoint with four omitted nines and pure selected lows is impossible. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open RankTwelveCrossing (flipBare)
open scoped Classical

theorem mixed_two_regular_pure_support_omitted_nines_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hCap : ∀ z ∈ H, bareDegree G z ≤ 9)
    (hTwo : ∀ z ∈ H, spokes G H z ≠ 8 → bareContacts G H z = 2)
    (hxH : x ∈ H) (e : Endpoint G H (bareRow G x)) (hxJ : x ∉ e.J)
    (hn : e.J.card = 12) (hw : e.width = 8) (hr : e.retainedLow x = 4)
    (hOthers : ∀ y ∈ (H \ (e.J ∩ H)).erase x,
      bareDegree G y = 9 ∧ spokes G H y = 7)
    (hPure : ∀ y ∈ e.J ∩ H, ∀ l ∈ lows H, G.Adj y l → Bare G y l) : False := by
  let S := e.J ∩ H
  let D := (lows H).filter fun l => bareContacts G S l = 0
  let L := e.J \ H
  have hSsub : S ⊆ H := inter_subset_right
  have hScard : S.card = 8 := hw
  have hSind : G.IsIndepSet S := by
    intro a ha' b hb' hne hab
    exact e.independent (mem_inter.mp ha').1 (mem_inter.mp hb').1 hne hab
  have hLcard : L.card = 4 := by
    have hh := card_sdiff_add_card_inter e.J H
    change L.card + e.width = e.J.card at hh
    omega
  have hLbare : L.filter (Bare G x) = L := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    change L.card ≤ e.retainedLow x
    omega
  have hLsub : L ⊆ D.filter (Bare G x) := by
    intro l hl
    have hlJ := (mem_sdiff.mp hl).1
    have hlH := (mem_sdiff.mp hl).2
    have hlBare : Bare G x l := (mem_filter.mp (hLbare.symm ▸ hl : l ∈ L.filter (Bare G x))).2
    have hZero : bareContacts G S l = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hyS := (mem_filter.mp hy).1
      have hyBare := (mem_filter.mp hy).2
      exact e.independent hlJ (mem_inter.mp hyS).1 hyBare.1.ne hyBare.1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hlH⟩,hZero⟩,hlBare⟩
  have hRow : 4 ≤ (D.filter (Bare G x)).card := by
    have hh := card_le_card hLsub
    omega
  have hxR : x ∈ H \ S := by
    refine mem_sdiff.mpr ⟨hxH,?_⟩
    intro hxS
    exact hxJ (mem_inter.mp hxS).1
  have hPrivate : ∀ y ∈ (H \ S).erase x, 3 ≤ (highBarePrivateFiber G H y).card := by
    intro y hy
    have hyH := (mem_sdiff.mp (mem_erase.mp hy).2).1
    obtain ⟨hy9,hy7⟩ := hOthers y hy
    exact mixed_two_regular_root_three_private_lows ctx hH ha h hm hCap hTwo hyH hy9 hy7
  have h16 : 16 ≤ D.card :=
    one_realized_row_at_least_sixteen H S D x hH hSsub hScard rfl hxR hRow hPrivate
  have hDis : Disjoint S D := Finset.disjoint_left.mpr (by
    intro y hyS hyD
    exact (mem_sdiff.mp (mem_filter.mp hyD).1).2 (hSsub hyS))
  have hOrd : ∀ y ∈ S, ∀ l ∈ D, ¬ G.Adj y l := by
    intro y hy l hl hAdj
    have hlLow := (mem_filter.mp hl).1
    have hyBare := hPure y hy l hlLow hAdj
    have hp : 0 < bareContacts G S l := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,flipBare hyBare⟩⟩
    have hz := (mem_filter.mp hl).2
    omega
  have h15 := Reservoir.anticomplete_eight_pool_bound_fifteen ctx.fourFree ctx.no14 ha.le
    hSind hScard hDis hOrd
  omega

#print axioms mixed_two_regular_pure_support_omitted_nines_impossible
end Erdos151.Order67.AfterIsolation
