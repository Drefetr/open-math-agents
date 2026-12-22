import Order67FourFiveNineteenFiveLinkWidths
import Order67FourFiveNineteenLowDegreeCounting
import Order67FourFiveNineteenThreeHigh

/-! The checked root profiles exclude 56 edges on nineteen vertices. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
private theorem nineteen_edge56_physical_profiles {G : SimpleGraph (Fin 19)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 56)
    {v : Fin 19} (hv : G.degree v = 5) :
    (∀ y, G.Adj v y → G.degree y ≤ 6) ∧ (nineteenSixNeighbors G v).card ≤ 3 ∧
    ((nineteenSixNeighbors G v).card = 2 → ∀ {x y}, G.Adj v x → G.Adj v y → G.Adj x y →
      (∀ {u}, G.Adj v u → u ≠ x → G.Adj x u) ∨ (∀ {u}, G.Adj v u → u ≠ y → G.Adj y u)) ∧
    ((nineteenSixNeighbors G v).card = 3 → ∀ {y}, G.Adj v y → G.degree y = 5 →
      ∃ z a b p, NineteenThreeHighCycle G v y z a b p) := by
  have hMin := four_five_nineteen_sparse_min_degree hG hGc (hEdges.trans (by decide))
  have hSide : (Gᶜ.neighborFinset v).card = 13 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide
    (fun _ _ => residual_thirteen_edges_ge_33)
  obtain ⟨i, eN, w, hN, _, hDegrees, hAdj, hModel⟩ :=
    four_five_root_width_labeled_atlas hG hGc v hv hMin hSide hFloor hEdges atlasLevel5Rows atlasEightCover5
  let rows := atlasLevel5Rows[i.val]?.getD #[]
  let degree (k : Fin 5) := 1 + residualRootNeighborDegree 5 rows k.val + w k
  change ∀ k, G.degree (eN k) = degree k at hDegrees
  change ∀ j k, G.Adj (eN j) (eN k) ↔ (atlasGraphOfRows rows).Adj j k at hAdj
  have hProfile := nineteen_five_link_width_profile i w hModel
  change NineteenFiveLinkWidthProfile rows degree at hProfile
  have hLabel {y : Fin 19} (hy : G.Adj v y) : ∃ k, eN k = y := by
    have hIn : y ∈ univ.map eN := hN.symm ▸ (G.mem_neighborFinset _ _).mpr hy
    obtain ⟨k, _, hk⟩ := mem_map.mp hIn
    exact ⟨k, hk⟩
  have hNear (k : Fin 5) : G.Adj v (eN k) := by
    apply (G.mem_neighborFinset _ _).mp
    rw [← hN]
    exact mem_map.mpr ⟨k, mem_univ _, rfl⟩
  have hSix : (nineteenSixNeighbors G v).card = ((univ : Finset (Fin 5)).filter fun k => degree k = 6).card := by
    unfold nineteenSixNeighbors
    rw [← hN, filter_map, card_map]
    congr 1
    ext k
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply, hDegrees]
  refine ⟨?_, hSix.trans_le hProfile.2.1, ?_, ?_⟩
  · intro y hy
    obtain ⟨k, rfl⟩ := hLabel hy
    exact (hDegrees k).trans_le (hProfile.1 k)
  · intro hTwo x y hx hy hxy
    obtain ⟨j, rfl⟩ := hLabel hx
    obtain ⟨k, rfl⟩ := hLabel hy
    have h := hProfile.2.2.1 (hSix.symm.trans hTwo) j k ((hAdj _ _).mp hxy)
    rcases h with hStar | hStar
    · left
      intro u hu hne
      obtain ⟨l, rfl⟩ := hLabel hu
      exact (hAdj j l).mpr (hStar l (fun he => hne (congrArg eN he)))
    · right
      intro u hu hne
      obtain ⟨l, rfl⟩ := hLabel hu
      exact (hAdj k l).mpr (hStar l (fun he => hne (congrArg eN he)))
  · intro hThree y hy hy5
    obtain ⟨j, rfl⟩ := hLabel hy
    have h := hProfile.2.2.2 (hSix.symm.trans hThree) j ((hDegrees j).symm.trans hy5)
    rcases hLabels : nineteenCycleLabels rows degree j with ⟨z, a, b, p⟩
    rw [hLabels] at h
    obtain ⟨hz5, hjz, hAll, ha6, hb6, hp6, hab, hMiss, hap, hbp, hFirst, hSecond⟩ := h
    refine ⟨eN z, eN a, eN b, eN p, {
      otherLowDegree := (hDegrees z).trans hz5
      otherLowAdj := hNear z
      lowEdge := (hAdj j z).mpr hjz
      allLow := ?_
      firstDegree := (hDegrees a).trans ha6
      secondDegree := (hDegrees b).trans hb6
      middleDegree := (hDegrees p).trans hp6
      firstAdj := hNear a
      secondAdj := hNear b
      middleAdj := hNear p
      endpointsNe := fun he => hab (eN.injective he)
      endpointsNonedge := fun he => hMiss ((hAdj a b).mp he)
      firstMiddle := (hAdj a p).mpr hap
      secondMiddle := (hAdj b p).mpr hbp
      firstCommon := ?_
      secondCommon := ?_ }⟩
    · intro u hu hu5
      obtain ⟨k, rfl⟩ := hLabel hu
      exact (hAll k ((hDegrees k).symm.trans hu5)).imp (congrArg eN) (congrArg eN)
    · intro u hu hu6
      obtain ⟨k, rfl⟩ := hLabel hu
      exact (hAdj j k).trans ((hFirst k ((hDegrees k).symm.trans hu6)).trans eN.injective.eq_iff.symm)
    · intro u hu hu6
      obtain ⟨k, rfl⟩ := hLabel hu
      exact (hAdj z k).trans ((hSecond k ((hDegrees k).symm.trans hu6)).trans eN.injective.eq_iff.symm)

open Classical in
theorem residual_nineteen_edges_ge_57_of_eighteen_floor {G : SimpleGraph (Fin 19)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hFloor : ∀ (B : SimpleGraph (Fin 18)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 5 → 49 ≤ B.edgeFinset.card) : 57 ≤ G.edgeFinset.card := by
  by_contra! hSmall
  have hEdges : G.edgeFinset.card = 56 := by
    have h := residual_nineteen_edges_ge_56 hG hGc
    omega
  let profile {v : Fin 19} (hv : G.degree v = 5) := nineteen_edge56_physical_profiles hG hGc hEdges.le hv
  have hInd := nineteen_three_high_independent hG hGc
    (fun hv => (profile hv).2.1)
    (fun hv hThree => (profile hv).2.2.2 hThree)
    (fun hv hTwo => (profile hv).2.2.1 hTwo)
  have hSixEq (v : Fin 19) (hv : G.degree v = 5) :
      ((G.neighborFinset v).filter fun y => 6 ≤ G.degree y) = nineteenSixNeighbors G v := by
    ext y
    simp only [nineteenSixNeighbors, mem_filter]
    constructor
    · rintro ⟨hy, hLo⟩
      have hHi := (profile hv).1 y ((G.mem_neighborFinset _ _).mp hy)
      exact ⟨hy, by omega⟩
    · exact fun ⟨hy, h⟩ => ⟨hy, h.ge⟩
  refine nineteen_edge56_absurd_of_three_high_lows_independent hG hGc hEdges hFloor
    (fun _ hv => (profile hv).1) ?_ ?_
  · intro v hv
    rw [hSixEq v hv]
    exact (profile hv).2.1
  · intro x y hx hy hx3 hy3 hxy
    rw [hSixEq x hx] at hx3
    rw [hSixEq y hy] at hy3
    exact hInd (mem_filter.mpr ⟨mem_univ _, hx, hx3⟩) (mem_filter.mpr ⟨mem_univ _, hy, hy3⟩) hxy.ne hxy

end Erdos151.Order67
