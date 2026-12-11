import Order67ThirteenHighTwelveSevenSpokeP3TwinProbes

/-! The two exterior pairs leave exactly two possible mates for the path ends. -/
namespace Erdos151.Order67.RankTwelveCrossing.SevenTenP3Frame

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}

open Classical in
noncomputable def twinResidual (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (u v : Fin 67) : Finset (Fin 67) :=
  (H \ eightTenHighs G H) \ (isolateExterior G H u ∪ isolateExterior G H v)

open Classical in
theorem twin_pairs_disjoint (F : SevenTenP3Frame G H k)
    {u v : Fin 67} (hu : u ∈ univ.map F.isolates) (hv : v ∈ univ.map F.isolates)
    (hUV : isolateExterior G H u ≠ isolateExterior G H v) (K : F.TwinProbe u) :
    Disjoint (isolateExterior G H u) (isolateExterior G H v) :=
  (K.toSixIsolateProbe.pair_cases (F.isolates_subset hu) (F.isolates_subset hv)
    (F.isolate_zero hu) (F.isolate_zero hv)).1 (K.opposite_selected v hv hUV.symm)

open Classical in
theorem twin_residual_card (F : SevenTenP3Frame G H k) (hH : H.card = 13)
    (hP : (eightTenHighs G H).card = 7)
    {u v : Fin 67} (hu : u ∈ univ.map F.isolates) (hv : v ∈ univ.map F.isolates)
    (hUV : isolateExterior G H u ≠ isolateExterior G H v) (K : F.TwinProbe u) :
    (twinResidual G H u v).card = 2 := by
  have hU := rank_twelve_eight_ten_isolate_neighbor_pair_card (F.isolates_subset hu) (F.isolate_zero hu)
  have hV := rank_twelve_eight_ten_isolate_neighbor_pair_card (F.isolates_subset hv) (F.isolate_zero hv)
  change (isolateExterior G H u).card = 2 at hU
  change (isolateExterior G H v).card = 2 at hV
  unfold twinResidual
  rw [card_sdiff_of_subset (union_subset (SixIsolateProbe.pair_outside u) (SixIsolateProbe.pair_outside v)),
    card_union_of_disjoint (F.twin_pairs_disjoint hu hv hUV K),hU,hV,
    card_sdiff_of_subset (show eightTenHighs G H ⊆ H from filter_subset _ _),hH,hP]

open Classical in
theorem twin_endpoint_mate (F : SevenTenP3Frame G H k) {u v : Fin 67}
    (K : F.TwinProbe u) (L : F.TwinProbe v) (i : Fin 3) (hi : i = 0 ∨ i = 2) :
    ∃ x ∈ twinResidual G H u v, (H \ eightTenHighs G H).filter (Bare G (F.path i)) = {x} := by
  have hCard := seven_ten_p3_endpoint_exterior_contact_count F i
    (hi.elim (fun h => Or.inl (congrArg Fin.val h)) (fun h => Or.inr (congrArg Fin.val h)))
  change ((H \ eightTenHighs G H).filter (Bare G (F.path i))).card = 1 at hCard
  obtain ⟨x,hx⟩ := card_eq_one.mp hCard
  have hxFilter := mem_filter.mp (hx.symm ▸ mem_singleton_self x)
  have hK : F.path i ∈ K.anchors := hi.elim (fun h => h.symm ▸ K.left_selected) (fun h => h.symm ▸ K.right_selected)
  have hL : F.path i ∈ L.anchors := hi.elim (fun h => h.symm ▸ L.left_selected) (fun h => h.symm ▸ L.right_selected)
  refine ⟨x,mem_sdiff.mpr ⟨hxFilter.1,?_⟩,hx⟩
  intro h
  rcases mem_union.mp h with h | h
  · exact K.indep hK (K.toSixIsolateProbe.pair_selected h) hxFilter.2.1.ne hxFilter.2.1
  · exact L.indep hL (L.toSixIsolateProbe.pair_selected h) hxFilter.2.1.ne hxFilter.2.1

open Classical in
theorem twin_residual_misses_isolates (F : SevenTenP3Frame G H k) {u v x : Fin 67}
    (hCover : univ.map F.isolates = sevenTenP3IsolateClass F u ∪ sevenTenP3IsolateClass F v)
    (hx : x ∈ twinResidual G H u v) : ∀ y ∈ univ.map F.isolates, ¬ Bare G x y := by
  intro y hy hxy
  have h : x ∈ isolateExterior G H y := mem_filter.mpr ⟨(mem_sdiff.mp hx).1,flipBare hxy⟩
  rcases mem_union.mp (hCover ▸ hy) with hy | hy
  · exact (mem_sdiff.mp hx).2 (mem_union_left _ ((mem_filter.mp hy).2 ▸ h))
  · exact (mem_sdiff.mp hx).2 (mem_union_right _ ((mem_filter.mp hy).2 ▸ h))

#print axioms twin_endpoint_mate
end Erdos151.Order67.RankTwelveCrossing.SevenTenP3Frame
