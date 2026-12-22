import Order67ThirteenHighTwelveSevenSpokeP3Shared
import Order67ThirteenHighTwelveEightSpokesCrossing

/-! With a shared mate, vertices of the two other cycles must meet each isolate's spoke row. -/
namespace Erdos151.Order67.RankTwelveCrossing.SevenTenP3Frame

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bareRow)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}

open Classical in
theorem shared_path_cycle (F : SevenTenP3Frame G H k) {x : Fin 67}
    (hx : x ∈ H \ eightTenHighs G H)
    (hAx : Bare G (F.path 0) x) (hBx : Bare G (F.path 2) x) :
    BareFourCycle G {F.path 0,F.path 2} {F.path 1,x} := by
  have hSep (i j : Fin 3) (h : i ≠ j) : F.path i ≠ F.path j := fun he => h (F.path.injective he)
  have hxSep (i : Fin 3) : F.path i ≠ x := fun he => (mem_sdiff.mp hx).2 (he ▸ F.path_family i)
  have two {a b : Fin 67} (h : a ≠ b) : ({a,b} : Finset (Fin 67)).card = 2 := by
    rw [card_insert_of_notMem (fun e => h (mem_singleton.mp e)),card_singleton]
  refine ⟨two (hSep 0 2 (by decide)),two (hxSep 1),?_,?_⟩
  · exact Finset.disjoint_left.mpr (by
      intro z hz hw
      rw [mem_insert,mem_singleton] at hz hw
      rcases hz with rfl | rfl
      · exact hw.elim (hSep 0 1 (by decide)) (hxSep 0)
      · exact hw.elim (hSep 2 1 (by decide)) (hxSep 2))
  · intro a ha b hb
    rw [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (F.path_adjacency 0 1 (by decide)).mpr (by decide)
    · exact hAx
    · exact flipBare ((F.path_adjacency 1 2 (by decide)).mpr (by decide))
    · exact hBx

open Classical in
theorem twin_cross_to_lows
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    {u t : Fin 67} (hu : u ∈ eightTenHighs G H) (ht : t ∈ H)
    (hCard : (isolateExterior G H u).card = 2) (hOut : t ∉ isolateExterior G H u)
    (hMiss : ∀ y ∈ isolateExterior G H u, ¬ G.Adj t y) (hPure : PureAt G t) :
    ∃ l ∈ bareRow G u \ H, Bare G t l := by
  obtain ⟨a,b,hab,hAB⟩ := card_eq_two.mp hCard
  have ha : a ∈ isolateExterior G H u := hAB.symm ▸ mem_insert_self _ _
  have hb : b ∈ isolateExterior G H u := hAB.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨huH,hu8,_⟩ := mem_filter.mp hu
  obtain ⟨l,hl,htl⟩ := rank_twelve_eight_spokes_other_high_meets_low_row ctx hH hAlpha huH hu8
    (mem_sdiff.mp (SixIsolateProbe.pair_outside u ha)).1 (mem_sdiff.mp (SixIsolateProbe.pair_outside u hb)).1
    ht hab (fun h => hOut (h.symm ▸ ha)) (fun h => hOut (h.symm ▸ hb))
    (mem_filter.mp ha).2 (mem_filter.mp hb).2 (hMiss a ha) (hMiss b hb)
  exact ⟨l,hl,hPure l htl⟩

open Classical in
theorem twin_cycle_subset (F : SevenTenP3Frame G H k) (u : Fin 67) :
    sevenTenP3IsolateClass F u ∪ isolateExterior G H u ⊆ H :=
  union_subset (fun _ h => (filter_subset _ _) (F.isolates_subset (mem_filter.mp h).1))
    ((SixIsolateProbe.pair_outside u).trans sdiff_subset)

open Classical in
theorem twin_cycles_disjoint (F : SevenTenP3Frame G H k) {u v : Fin 67}
    (hUV : isolateExterior G H u ≠ isolateExterior G H v)
    (hPair : Disjoint (isolateExterior G H u) (isolateExterior G H v)) :
    Disjoint (sevenTenP3IsolateClass F u ∪ isolateExterior G H u)
      (sevenTenP3IsolateClass F v ∪ isolateExterior G H v) := by
  apply Finset.disjoint_left.mpr
  intro t hu hv
  rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
  · exact hUV ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)
  · exact (mem_sdiff.mp (SixIsolateProbe.pair_outside v hv)).2 (F.isolates_subset (mem_filter.mp hu).1)
  · exact (mem_sdiff.mp (SixIsolateProbe.pair_outside u hu)).2 (F.isolates_subset (mem_filter.mp hv).1)
  · exact Finset.disjoint_left.mp hPair hu hv

open Classical in
theorem twin_and_path_disjoint (F : SevenTenP3Frame G H k) {u x : Fin 67}
    (hx : x ∈ H \ eightTenHighs G H) (hxQ : x ∉ isolateExterior G H u) :
    Disjoint (sevenTenP3IsolateClass F u ∪ isolateExterior G H u)
      (({F.path 0,F.path 2} : Finset _) ∪ {F.path 1,x}) := by
  have hPath (i : Fin 3) : F.path i ∉ sevenTenP3IsolateClass F u ∪ isolateExterior G H u := by
    intro h
    rcases mem_union.mp h with h | h
    · exact Finset.disjoint_left.mp F.disjoint (mem_map.mpr ⟨i,mem_univ _,rfl⟩) (mem_filter.mp h).1
    · exact (mem_sdiff.mp (SixIsolateProbe.pair_outside u h)).2 (F.path_family i)
  have hX : x ∉ sevenTenP3IsolateClass F u ∪ isolateExterior G H u := by
    intro h
    exact (mem_union.mp h).elim (fun h => (mem_sdiff.mp hx).2 (F.isolates_subset (mem_filter.mp h).1)) hxQ
  apply Finset.disjoint_left.mpr
  intro t ht ht'
  simp only [mem_union,mem_insert,mem_singleton] at ht'
  rcases ht' with (rfl | rfl) | (rfl | rfl)
  · exact hPath 0 ht
  · exact hPath 2 ht
  · exact hPath 1 ht
  · exact hX ht

open Classical in
theorem path_cycle_subset (F : SevenTenP3Frame G H k) {x : Fin 67} (hx : x ∈ H) :
    (({F.path 0,F.path 2} : Finset _) ∪ {F.path 1,x}) ⊆ H := by
  have h (i : Fin 3) : F.path i ∈ H := (filter_subset _ _) (F.path_family i)
  exact union_subset (insert_subset (h 0) (singleton_subset_iff.mpr (h 2)))
    (insert_subset (h 1) (singleton_subset_iff.mpr hx))

open Classical in
theorem shared_cycle_crossings (F : SevenTenP3Frame G H k)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    {u v x y : Fin 67} (hu : u ∈ univ.map F.isolates) (hv : v ∈ univ.map F.isolates)
    (hUV : isolateExterior G H u ≠ isolateExterior G H v) (K : F.TwinProbe u)
    (hx : x ∈ twinResidual G H u v) (hxy : Bare G x y) (hxPure : PureAt G x)
    (hUlinks : ∀ t ∈ isolateExterior G H u, Bare G t y)
    (hVlinks : ∀ t ∈ isolateExterior G H v, Bare G t y ∧ PureAt G t) :
    ∀ t ∈ (sevenTenP3IsolateClass F v ∪ isolateExterior G H v) ∪
      (({F.path 0,F.path 2} : Finset _) ∪ {F.path 1,x}), ∃ l ∈ bareRow G u \ H, Bare G t l := by
  let C := sevenTenP3IsolateClass F v ∪ isolateExterior G H v
  let D := ({F.path 0,F.path 2} : Finset _) ∪ {F.path 1,x}
  have hxX := (mem_sdiff.mp hx).1
  have hUP := F.isolates_subset hu
  have hCard := rank_twelve_eight_ten_isolate_neighbor_pair_card hUP (F.isolate_zero hu)
  have hC := F.twin_cycles_disjoint hUV (F.twin_pairs_disjoint hu hv hUV K)
  have hD := F.twin_and_path_disjoint hxX (fun h => (mem_sdiff.mp hx).2 (mem_union_left _ h))
  have hFamilyPure (z : Fin 67) (hz : z ∈ eightTenHighs G H) : PureAt G z := by
    obtain ⟨hzH,hz8,hz10⟩ := mem_filter.mp hz
    exact rank_twelve_eight_ten_pure ctx hH hAlpha hzH hz10 hz8
  intro t ht
  have hTH : t ∈ H := union_subset (F.twin_cycle_subset v) (F.path_cycle_subset (mem_sdiff.mp hxX).1) ht
  have hOut : t ∉ isolateExterior G H u := by
    intro h
    have ht' : t ∈ C ∨ t ∈ D := mem_union.mp ht
    exact ht'.elim (Finset.disjoint_left.mp hC (mem_union_right _ h))
      (Finset.disjoint_left.mp hD (mem_union_right _ h))
  apply twin_cross_to_lows ctx hH hAlpha hUP hTH hCard hOut
  · intro z hz htz
    have hZJ := K.toSixIsolateProbe.pair_selected hz
    have hNe : t ≠ z := fun he => hOut (he.symm ▸ hz)
    rcases mem_union.mp ht with h | h
    · rcases mem_union.mp h with htI | htQ
      · obtain ⟨htIso,htV⟩ := mem_filter.mp htI
        exact K.indep (K.opposite_selected t htIso (fun he => hUV (he.symm.trans htV))) hZJ hNe htz
      · exact (hVlinks t htQ).1.2 ⟨z,htz.symm,(hUlinks z hz).1⟩
    · simp only [mem_union,mem_insert,mem_singleton] at h
      rcases h with (rfl | rfl) | (rfl | rfl)
      · exact K.indep K.left_selected hZJ hNe htz
      · exact K.indep K.right_selected hZJ hNe htz
      · exact F.pathFrame.path_center_misses_exterior (SixIsolateProbe.pair_outside u hz)
          (hFamilyPure _ (F.path_family 1) z htz)
      · exact hxy.2 ⟨z,htz.symm,(hUlinks z hz).1⟩
  · rcases mem_union.mp ht with h | h
    · rcases mem_union.mp h with htI | htQ
      · exact hFamilyPure t (F.isolates_subset (mem_filter.mp htI).1)
      · exact (hVlinks t htQ).2
    · simp only [mem_union,mem_insert,mem_singleton] at h
      rcases h with (rfl | rfl) | (rfl | rfl)
      · exact hFamilyPure _ (F.path_family 0)
      · exact hFamilyPure _ (F.path_family 2)
      · exact hFamilyPure _ (F.path_family 1)
      · exact hxPure

#print axioms shared_cycle_crossings
end Erdos151.Order67.RankTwelveCrossing.SevenTenP3Frame
