import Order67ThirteenHighTwelveEightTenSixP3Neighbors

/-! The remaining exterior high sees both endpoints of the path. -/
namespace Erdos151.Order67.RankTwelveCrossing.SixHubPathFrame

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
noncomputable def pairUnion (f : SixHubPathFrame G H 3) : Finset (Fin 67) :=
  f.isolateSet.biUnion (isolateExterior G H)

open Classical in
theorem p3_exterior_residual (f : SixHubPathFrame G H 3)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP6 : (eightTenHighs G H).card = 6) :
    ∃ z ∈ H \ eightTenHighs G H, (H \ eightTenHighs G H) \ f.pairUnion = {z} ∧
      Bare G (f.path 0) z ∧ Bare G (f.path 2) z := by
  let P := eightTenHighs G H
  let X := H \ P
  let I := f.isolateSet
  let R := isolateExterior G H
  let Y := f.pairUnion
  have hPH : P ⊆ H := filter_subset _ _
  have hI (u : Fin 67) (hu : u ∈ I) : u ∈ P := (mem_sdiff.mp hu).1
  have hPairs : (I : Set (Fin 67)).PairwiseDisjoint R := by
    intro u hu v hv huv
    obtain ⟨K⟩ := f.p3_probe_exists ctx hH hAlpha hP6 hu
    exact (K.toSixIsolateProbe.pair_cases (hI u hu) (hI v hv) (f.isolates u hu) (f.isolates v hv)).1
      (K.other_selected v hv huv.symm)
  have hPair2 (u : Fin 67) (hu : u ∈ I) : (R u).card = 2 :=
    rank_twelve_eight_ten_isolate_neighbor_pair_card (hI u hu) (f.isolates u hu)
  have hYsub : Y ⊆ X := fun _ h => by
    obtain ⟨u,_,hx⟩ := mem_biUnion.mp h
    exact SixIsolateProbe.pair_outside u hx
  have hY6 : Y.card = 6 := by
    change (I.biUnion R).card = 6
    rw [card_biUnion hPairs,sum_congr rfl hPair2,sum_const,smul_eq_mul,f.three_isolates hP6]
  have hX7 : X.card = 7 := by
    change (H \ P).card = 7
    rw [card_sdiff_of_subset hPH,hH,hP6]
  have hR1 : (X \ Y).card = 1 := by rw [card_sdiff_of_subset hYsub,hX7,hY6]
  obtain ⟨z,hz⟩ := card_eq_one.mp hR1
  have hzMem : z ∈ X \ Y := hz.symm ▸ mem_singleton_self z
  have hzX := (mem_sdiff.mp hzMem).1
  have hEnd (i : Fin 3) (hi : i = 0 ∨ i = 2) : Bare G (f.path i) z := by
    have hi1 : i ≠ 1 := by rcases hi with rfl | rfl <;> decide
    obtain ⟨x,hx,hix⟩ := f.path_end_has_exterior hi1
    have hxY : x ∉ Y := by
      intro h
      obtain ⟨u,hu,hxu⟩ := mem_biUnion.mp h
      obtain ⟨K⟩ := f.p3_probe_exists ctx hH hAlpha hP6 hu
      have hPath : f.path i ∈ K.anchors := hi.elim (fun he => he.symm ▸ K.left_selected)
        (fun he => he.symm ▸ K.right_selected)
      exact K.indep hPath (K.toSixIsolateProbe.pair_selected hxu) hix.1.ne hix.1
    have hxZ : x = z := mem_singleton.mp (hz ▸ (show x ∈ X \ Y from mem_sdiff.mpr ⟨hx,hxY⟩))
    exact hxZ ▸ hix
  exact ⟨z,hzX,hz,hEnd 0 (Or.inl rfl),hEnd 2 (Or.inr rfl)⟩

open Classical in
theorem p3_exterior_high_degree_two (f : SixHubPathFrame G H 3)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP6 : (eightTenHighs G H).card = 6) {z : Fin 67}
    (hzX : z ∈ H \ eightTenHighs G H)
    (hz : (H \ eightTenHighs G H) \ f.pairUnion = {z})
    (h0 : Bare G (f.path 0) z) (h2 : Bare G (f.path 2) z) :
    bareContacts G H z = 2 := by
  let P := eightTenHighs G H
  let X := H \ P
  let I := f.isolateSet
  let Y := f.pairUnion
  let ends : Finset (Fin 67) := {f.path 0,f.path 2}
  have hPH : P ⊆ H := filter_subset _ _
  have hzH := (mem_sdiff.mp hzX).1
  have hzMem : z ∈ X \ Y := hz.symm ▸ mem_singleton_self z
  have hzOut := (mem_sdiff.mp hzMem).2
  have hEnds2 : ends.card = 2 := by
    have hNot : f.path 0 ∉ ({f.path 2} : Finset (Fin 67)) :=
      fun h => (by decide : (0 : Fin 3) ≠ 2) (f.path.injective (mem_singleton.mp h))
    change (insert (f.path 0) ({f.path 2} : Finset (Fin 67))).card = 2
    rw [card_insert_of_notMem hNot,card_singleton]
  have hEndsP : ends ⊆ P := insert_subset (f.path_family 0) (singleton_subset_iff.mpr (f.path_family 2))
  have hEndsBare : ∀ x ∈ ends, Bare G z x := by
    intro x hx
    change x ∈ ({f.path 0,f.path 2} : Finset (Fin 67)) at hx
    rw [mem_insert,mem_singleton] at hx
    exact hx.elim (fun he => he.symm ▸ flipBare h0) (fun he => he.symm ▸ flipBare h2)
  have hMissI (x : Fin 67) (hx : x ∈ I) : ¬ Bare G z x := fun h =>
    hzOut (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hzX,flipBare h⟩⟩)
  have hMissY (x : Fin 67) (hx : x ∈ Y) : ¬ Bare G z x := by
    intro hzx
    obtain ⟨u,hu,hxu⟩ := mem_biUnion.mp hx
    obtain ⟨K⟩ := f.p3_probe_exists ctx hH hAlpha hP6 hu
    have hxX := SixIsolateProbe.pair_outside u hxu
    have hzNotJ : z ∉ K.anchors := fun h => K.indep K.left_selected h h0.1.ne h0.1
    have hTwo := K.columns z (mem_sdiff.mpr ⟨hzH,hzNotJ⟩)
    have hS : ends ⊆ (K.anchors ∩ H).filter (Bare G z) := by
      intro y hy
      have hySel : y ∈ K.anchors := by
        change y ∈ ({f.path 0,f.path 2} : Finset (Fin 67)) at hy
        rw [mem_insert,mem_singleton] at hy
        exact hy.elim (fun he => he.symm ▸ K.left_selected) (fun he => he.symm ▸ K.right_selected)
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hySel,hPH (hEndsP hy)⟩,hEndsBare y hy⟩
    have hEq : ends = (K.anchors ∩ H).filter (Bare G z) :=
      eq_of_subset_of_card_le hS (by rw [hEnds2]; exact hTwo.le)
    have hXSel : x ∈ (K.anchors ∩ H).filter (Bare G z) :=
      mem_filter.mpr ⟨mem_inter.mpr ⟨K.toSixIsolateProbe.pair_selected hxu,(mem_sdiff.mp hxX).1⟩,hzx⟩
    exact (mem_sdiff.mp hxX).2 (hEndsP (hEq.symm ▸ hXSel))
  have hEq : H.filter (Bare G z) = ends := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨hxH,hzx⟩ := mem_filter.mp hx
      by_cases hxP : x ∈ P
      · by_cases hxPath : x ∈ f.vertices
        · obtain ⟨i,_,rfl⟩ := mem_map.mp hxPath
          have hi : i ≠ 1 := fun he => f.path_center_misses_exterior hzX (he ▸ flipBare hzx)
          have hEnds : i = 0 ∨ i = 2 := by fin_cases i <;> simp_all
          change f.path i ∈ ({f.path 0,f.path 2} : Finset (Fin 67))
          rcases hEnds with rfl | rfl <;> simp
        · exact (hMissI x (mem_sdiff.mpr ⟨hxP,hxPath⟩) hzx).elim
      · have hxX : x ∈ X := mem_sdiff.mpr ⟨hxH,hxP⟩
        by_cases hxY : x ∈ Y
        · exact (hMissY x hxY hzx).elim
        · have hxZ : x = z := mem_singleton.mp (hz ▸ (show x ∈ X \ Y from mem_sdiff.mpr ⟨hxX,hxY⟩))
          exact (hzx.1.ne hxZ.symm).elim
    · exact fun x hx => mem_filter.mpr ⟨hPH (hEndsP hx),hEndsBare x hx⟩
  change (H.filter (Bare G z)).card = 2
  rw [hEq,hEnds2]

#print axioms p3_exterior_high_degree_two
end Erdos151.Order67.RankTwelveCrossing.SixHubPathFrame
