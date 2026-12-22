import Order67PEmptyFiveMixedLeafTopology

/-! Matching structure forced by a five-hub mixed terminal. -/
namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical

private theorem bare_symm_five_matching {G : SimpleGraph (Fin 67)} {a b : Fin 67}
    (h : Bare G a b) : Bare G b a := by
  refine ⟨h.1.symm, ?_⟩
  rintro ⟨x, hxb, hxa⟩
  exact h.2 ⟨x, hxa, hxb⟩

/-- With five eight-spoke highs and at least one bare mixed edge, their bare
high graph has no internal U-edge, and the mixed edges form a matching: each
U leaf and each X parent has at most one such edge. -/
theorem noP_five_mixed_bare_graph_is_matching
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5)
    (hMixed : ∃ u ∈ H.filter (fun y => spokes G H y = 8),
      ∃ p ∈ H \ (H.filter (fun y => spokes G H y = 8)), Bare G u p) :
    (∀ p ∈ H \ (H.filter (fun y => spokes G H y = 8)),
      ∀ u ∈ H.filter (fun y => spokes G H y = 8),
      ∀ v ∈ H.filter (fun y => spokes G H y = 8),
        Bare G u p → Bare G v p → u = v) ∧
    (∀ u ∈ H.filter (fun y => spokes G H y = 8),
      bareContacts G H u ≤ 1) ∧
    (∀ u ∈ H.filter (fun y => spokes G H y = 8),
      ∀ v ∈ H.filter (fun y => spokes G H y = 8), ¬ Bare G u v) := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  have hNoParentDouble : ∀ p ∈ X, ∀ u ∈ U, ∀ v ∈ U,
      Bare G u p → Bare G v p → u = v := by
    intro p hp u hu v hv hup hvp
    by_contra huv
    have huH := (mem_filter.mp hu).1
    have hu8 := (mem_filter.mp hu).2
    have hpH := (mem_sdiff.mp hp).1
    have hpNot8 : spokes G H p ≠ 8 := by
      intro hp8
      exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hpH, hp8⟩)
    obtain ⟨J, hJ, _, hpJ, huNotJ, _, _, _, hK4, _⟩ :=
      noP_five_bare_mixed_edge_twelve_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
        huH hu8 hpH hpNot8 hup
    have hDiff : (U \ J).card = 1 := by
      have hPart := card_sdiff_add_card_inter U J
      rw [inter_comm U J, hCount, hK4] at hPart
      omega
    have hvJ : v ∈ J := by
      by_contra hvNotJ
      have hPair : ({u, v} : Finset (Fin 67)) ⊆ U \ J := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_sdiff.mpr ⟨hu, huNotJ⟩
        · exact mem_sdiff.mpr ⟨hv, hvNotJ⟩
      have hCard := card_le_card hPair
      rw [card_pair huv, hDiff] at hCard
      omega
    have hpv : p ≠ v := by
      intro heq
      subst p
      exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_filter.mp hv).1,
        (mem_filter.mp hv).2⟩)
    exact (hJ hpJ hvJ hpv (hvp.1.symm))
  have hOneU : ∀ u ∈ U, bareContacts G H u ≤ 1 := by
    intro u hu
    have huH := (mem_filter.mp hu).1
    have hu8 := (mem_filter.mp hu).2
    exact noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes
      hAlpha hP huH hu8
  have hNoInternal : ∀ u ∈ U, ∀ v ∈ U, ¬ Bare G u v := by
    intro a ha b hb hab
    obtain ⟨u, hu, p, hp, hup⟩ := hMixed
    have huH := (mem_filter.mp hu).1
    have hu8 := (mem_filter.mp hu).2
    have hpH := (mem_sdiff.mp hp).1
    have hpNot8 : spokes G H p ≠ 8 := by
      intro hp8
      exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hpH, hp8⟩)
    have hpNotU : p ∉ U := fun hpU => hpNot8 (mem_filter.mp hpU).2
    obtain ⟨_, hLeafNeighbors⟩ := noP_five_bare_mixed_endpoint_is_high_leaf
      hG hNo14 hH hLow hSpokes hAlpha hP huH hu8 hpH hup
    have huNeA : u ≠ a := by
      intro heq
      subst a
      have hAdj := mem_filter.mpr ⟨(mem_filter.mp hb).1, hab.1⟩
      have hEq : b = p := by simpa [hLeafNeighbors] using hAdj
      exact hpNotU (hEq ▸ hb)
    have huNeB : u ≠ b := by
      intro heq
      subst b
      have hBA := bare_symm_five_matching hab
      have hAdj := mem_filter.mpr ⟨(mem_filter.mp ha).1, hBA.1⟩
      have hEq : a = p := by simpa [hLeafNeighbors] using hAdj
      exact hpNotU (hEq ▸ ha)
    have hJFacts := noP_five_bare_mixed_edge_twelve_terminal
      hG hNo14 hH hLow hSpokes hAlpha hP hCount huH hu8 hpH hpNot8 hup
    obtain ⟨J, hJ, _, hpJ, huNotJ, _, _, _, hK4, _⟩ := hJFacts
    have hDiff : (U \ J).card = 1 := by
      have hPart := card_sdiff_add_card_inter U J
      rw [inter_comm U J, hCount, hK4] at hPart
      omega
    have haJ : a ∈ J := by
      by_contra haNotJ
      have hPair : ({u, a} : Finset (Fin 67)) ⊆ U \ J := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_sdiff.mpr ⟨hu, huNotJ⟩
        · exact mem_sdiff.mpr ⟨ha, haNotJ⟩
      have hCard := card_le_card hPair
      rw [card_pair huNeA, hDiff] at hCard
      omega
    have hbJ : b ∈ J := by
      by_contra hbNotJ
      have hPair : ({u, b} : Finset (Fin 67)) ⊆ U \ J := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_sdiff.mpr ⟨hu, huNotJ⟩
        · exact mem_sdiff.mpr ⟨hb, hbNotJ⟩
      have hCard := card_le_card hPair
      rw [card_pair huNeB, hDiff] at hCard
      omega
    have habNe : a ≠ b := hab.1.ne
    exact hJ haJ hbJ habNe hab.1
  exact ⟨hNoParentDouble, hOneU, hNoInternal⟩

#print axioms noP_five_mixed_bare_graph_is_matching

end Erdos151.Order67.ThirteenHighThirteen
