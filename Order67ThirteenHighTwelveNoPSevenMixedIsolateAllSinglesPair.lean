import Order67ThirteenHighTwelveNoPSevenMixedIsolateAllSingles
import Order67PEmptySevenMixedIsolateAllSingles
import Order67PEmptyEightZeroPairK6

/-! A six-hub terminal produces a pair intersecting every terminal omission. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_seven_mixed_isolate_six_hub_hitting_pair
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u p z : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    u ∈ U → p ∈ X → Bare G u p → u ∉ J → p ∈ J → G.IsIndepSet J →
    z ∈ J ∩ U → (J ∩ U).card = 6 → bareContacts G (J \ H) u = 5 →
    (∀ a ≠ u, bareContacts G J a ≤ 2) →
    ∃ v ∈ U, v ≠ u ∧ v ≠ z ∧
      ∀ T : Finset (Fin 67), z ∈ T →
        (∀ a ∉ H, bareContacts G T a ≤ 2) → u ∉ T ∨ v ∉ T := by
  intro U X hu hp hup huJ hpJ hJ hz hSix hFive hCap
  have hUH : U ⊆ H := filter_subset _ _
  have hpH := (mem_sdiff.mp hp).1
  have hpU := (mem_sdiff.mp hp).2
  have hu8 := (mem_filter.mp hu).2
  let C := (lows H).filter (Bare G u)
  let R := C \ (J \ H)
  have hR : R.card = 3 := eight_spoke_terminal_discards_three_bare_low_neighbors hu8 hFive
  have hLowR (a : Fin 67) (ha : a ∈ R) : a ∉ H :=
    (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp ha).1).1).2
  have hEach (x : Fin 67) (hx : x ∈ J ∩ U) : 0 < bareContacts G R x := by
    obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
    have hxu : x ≠ u := fun he => huJ (he ▸ hxJ)
    have hxp : x ≠ p := fun he => hpU (he ▸ hxU)
    have hxMiss : ¬ G.Adj x p := hJ hxJ hpJ hxp
    have hpMiss : ∀ a ∈ C, ¬ G.Adj p a := fun a ha hpa =>
      (mem_filter.mp ha).2.2 ⟨p,hup.1.symm,hpa⟩
    have hxMeets : ∃ a ∈ C, G.Adj x a := by
      by_contra! hxAll
      have hClique := rank_twelve_seven_mark_missing_spokes_clique ctx hH hAlpha hP (hUH hu) hu8
      exact hxMiss (hClique x (mem_filter.mpr ⟨hUH hxU,hxu,hxAll⟩)
        p (mem_filter.mpr ⟨hpH,hup.1.ne.symm,hpMiss⟩) hxp)
    obtain ⟨a,ha,hxa⟩ := hxMeets
    have haLow := (mem_sdiff.mp (mem_filter.mp ha).1).2
    have hxa := rank_twelve_seven_mark_low_purity ctx hH hAlpha hP
      x (hUH hxU) (mem_filter.mp hxU).2 a haLow hxa
    exact card_pos.mpr ⟨a,mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨ha,fun he => hJ hxJ (mem_sdiff.mp he).1 hxa.1.ne hxa.1⟩,hxa⟩⟩
  have hCapR (a : Fin 67) (ha : a ∈ R) : bareContacts G (J ∩ U) a ≤ 2 := by
    have han : a ≠ u := fun h => hLowR a ha (h ▸ hUH hu)
    exact (card_le_card (filter_subset_filter _ inter_subset_left)).trans (hCap a han)
  obtain ⟨a,ha,v,hv,hza,hav⟩ :=
    six_hubs_through_three_discarded_lows hSix hR hz hEach hCapR
  obtain ⟨hvz,hvJU⟩ := mem_erase.mp hv
  obtain ⟨hvJ,hvU⟩ := mem_inter.mp hvJU
  have hvu : v ≠ u := fun he => huJ (he ▸ hvJ)
  have huz : u ≠ z := fun he => huJ (he.symm ▸ (mem_inter.mp hz).1)
  refine ⟨v,hvU,hvu,hvz,?_⟩
  intro T hzT hT
  by_contra! hBoth
  have hau := (mem_filter.mp (mem_sdiff.mp ha).1).2
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨c,hcb,hca⟩ => h.2 ⟨c,hca,hcb⟩⟩
  have hSub : ({u,v,z} : Finset (Fin 67)) ⊆ T.filter (Bare G a) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨hBoth.1,hRev hau⟩
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨hBoth.2,hav⟩
    · obtain rfl := mem_singleton.mp hx
      exact mem_filter.mpr ⟨hzT,hRev hza⟩
  have hThree := card_le_card hSub
  rw [card_insert_of_notMem (by simp [hvu.symm,huz]),card_pair hvz] at hThree
  change 2 + 1 ≤ bareContacts G T a at hThree
  have hTwo := hT a (hLowR a ha)
  omega

#print axioms rank_twelve_no_p_seven_mixed_isolate_six_hub_hitting_pair
end Erdos151.Order67.ThirteenHighThirteen
