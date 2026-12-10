import Order67PEmptyFiveMixedEdgeTerminal

/-! Discarded-spoke incidence at the forced five-hub mixed terminal. -/
namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open Classical

private theorem bare_symm_five_mixed {G : SimpleGraph (Fin 67)} {a b : Fin 67}
    (h : Bare G a b) : Bare G b a := by
  refine ⟨h.1.symm, ?_⟩
  rintro ⟨x, hxb, hxa⟩
  exact h.2 ⟨x, hxa, hxb⟩

/-- A bare mixed edge at a five-hub empty-P branch forces a local twelve
terminal. Among the three discarded spokes of the eight-spoke endpoint, one
is bare-adjacent to that endpoint and at least two selected eight-spoke highs. -/
theorem noP_five_bare_mixed_edge_forces_triple_low
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5)
    {u p : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hp : p ∈ H) (hpNot8 : spokes G H p ≠ 8) (hEdge : Bare G u p) :
    ∃ (J : Finset (Fin 67)), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ p ∈ J ∧ u ∉ J ∧
      J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧
      (J ∩ (H.filter fun y => spokes G H y = 8)).card = 4 ∧
      (∑ y ∈ J ∩ H, (7 - spokes G H y)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u,
          (2 - bareContacts G (J ∩ H) y -
            (if y ∈ H.filter fun y => spokes G H y = 8 then 1 else 0))) ≤ 1 ∧
      (∃ (x : Fin 67), x ∈ (lows H).filter (Bare G u) \ J ∧ Bare G u x ∧
        2 ≤ bareContacts G (J ∩ (H.filter fun y => spokes G H y = 8)) x) := by
  obtain ⟨J, hJ, hLocal, hpJ, huNotJ, hJ12, hWidth, hRet, hK4, hBudget⟩ :=
    noP_five_bare_mixed_edge_twelve_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hu hu8 hp hpNot8 hEdge
  refine ⟨J, hJ, hLocal, hpJ, huNotJ, hJ12, hWidth, hRet, hK4, hBudget, ?_⟩
  let U := H.filter fun y => spokes G H y = 8
  let C := (lows H).filter (Bare G u)
  let K := J ∩ U
  let D := C \ J
  let fiber := fun x : Fin 67 => K.filter fun y => Bare G x y
  let W := D.biUnion fiber
  have hCcard : C.card = 8 := by simpa [C, spokes, lows, bareContacts] using hu8
  have hKcard : K.card = 4 := by simpa [K, U] using hK4
  have hRetSet : C ∩ J = (J \ H).filter (Bare G u) := by
    ext x
    simp only [C, mem_inter, mem_filter, mem_sdiff, lows]
    constructor
    · rintro ⟨⟨⟨_, hxH⟩, hxBare⟩, hxJ⟩
      exact ⟨⟨hxJ, hxH⟩, hxBare⟩
    · rintro ⟨⟨hxJ, hxH⟩, hxBare⟩
      exact ⟨⟨⟨mem_univ x, hxH⟩, hxBare⟩, hxJ⟩
  have hRcard : (C ∩ J).card = 5 := by
    rw [hRetSet]
    simpa [bareContacts] using hRet
  have hDcard : D.card = 3 := by
    have hPart := card_sdiff_add_card_inter C J
    change D.card + (C ∩ J).card = C.card at hPart
    rw [hRcard, hCcard] at hPart
    omega
  have hClique := noP_highs_missing_eight_low_spokes_form_clique
    hG hNo14 hH hLow hSpokes hAlpha hP hu hu8
  have hpMiss (x : Fin 67) (hx : x ∈ C) : ¬ G.Adj p x := by
    intro hpx
    exact hEdge.2 ⟨x, (mem_filter.mp hx).2.1.symm, hpx.symm⟩
  have hKContact (q : Fin 67) (hq : q ∈ K) : ∃ x ∈ C, G.Adj q x := by
    have hqJ := (mem_inter.mp hq).1
    have hqU := (mem_inter.mp hq).2
    have hqH := (mem_filter.mp hqU).1
    have hq8 := (mem_filter.mp hqU).2
    by_contra hNo
    have hqMiss (x : Fin 67) (hx : x ∈ C) : ¬ G.Adj q x := by
      intro hqx
      exact hNo ⟨x, hx, hqx⟩
    let M := H.filter fun v => v ≠ u ∧ ∀ x ∈ C, ¬ G.Adj v x
    have hpM : p ∈ M := mem_filter.mpr ⟨hp, by
      refine ⟨?_, ?_⟩
      · intro hEq
        subst p
        exact hpNot8 hu8
      · exact hpMiss⟩
    have hqM : q ∈ M := mem_filter.mpr ⟨hqH, by
      refine ⟨?_, hqMiss⟩
      intro hEq
      subst q
      exact huNotJ hqJ⟩
    have hpq : p ≠ q := by
      intro heq
      subst q
      exact hpNot8 hq8
    have hpqAdj := hClique p hpM q hqM hpq
    exact hJ hqJ hpJ hpq.symm hpqAdj.symm
  have hKsub : K ⊆ W := by
    intro q hq
    obtain ⟨x, hxC, hqx⟩ := hKContact q hq
    have hqH := (mem_filter.mp (mem_inter.mp hq).2).1
    have hq8 := (mem_filter.mp (mem_inter.mp hq).2).2
    have hxNotJ : x ∉ J := by
      intro hxJ
      exact hJ (mem_inter.mp hq).1 hxJ (by
        intro heq
        subst x
        exact (mem_sdiff.mp (mem_filter.mp hxC).1).2 (mem_filter.mp (mem_inter.mp hq).2).1) hqx
    have hxLow : x ∉ H := (mem_sdiff.mp (mem_filter.mp hxC).1).2
    have hqxBare := noP_eight_spoke_low_purity hG hNo14 hH hLow hSpokes
      hAlpha hP q hqH hq8 x hxLow hqx
    exact mem_biUnion.mpr ⟨x, mem_sdiff.mpr ⟨hxC, hxNotJ⟩,
      mem_filter.mpr ⟨hq, (bare_symm_five_mixed hqxBare)⟩⟩
  by_contra hNoShared
  have hFiber (x : Fin 67) (hx : x ∈ D) : (fiber x).card ≤ 1 := by
    by_contra hLarge
    have hTwo : 2 ≤ (fiber x).card := by omega
    have hxBare : Bare G u x := (mem_filter.mp (mem_sdiff.mp hx).1).2
    have hContact : 2 ≤ bareContacts G K x := by
      simpa [fiber, bareContacts, K] using hTwo
    exact hNoShared ⟨x, hx, hxBare, hContact⟩
  have hWupper : W.card ≤ ∑ x ∈ D, (fiber x).card := card_biUnion_le
  have hSum : (∑ x ∈ D, (fiber x).card) ≤ D.card := by
    calc
      _ ≤ ∑ x ∈ D, (1 : ℕ) := sum_le_sum (fun x hx => hFiber x hx)
      _ = D.card := by simp
  have hContr : False := by
    have hKleW := card_le_card hKsub
    rw [hDcard] at hSum
    omega
  exact hContr

#print axioms noP_five_bare_mixed_edge_forces_triple_low

end Erdos151.Order67.ThirteenHighThirteen
