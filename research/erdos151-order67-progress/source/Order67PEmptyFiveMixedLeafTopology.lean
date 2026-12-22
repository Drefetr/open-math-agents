import Order67PEmptyFiveMixedTripleLow

/-! A bare mixed leaf has a unique ordinary high mate. -/
namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open Classical

/-- In the five-hub empty-P branch, the eight-spoke endpoint of a bare mixed
edge has no other ordinary high neighbor. Its only high contact is its bare
mate. -/
theorem noP_five_bare_mixed_endpoint_is_high_leaf
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    {u p : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hp : p ∈ H) (hEdge : Bare G u p) :
    bareContacts G H u = 1 ∧ H.filter (G.Adj u) = {p} := by
  have hUpper := noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes
    hAlpha hP hu hu8
  have hLower : 1 ≤ bareContacts G H u := by
    have hpIn : p ∈ H.filter (Bare G u) := mem_filter.mpr ⟨hp, hEdge⟩
    have hPos : 0 < (H.filter (Bare G u)).card := card_pos.mpr ⟨p, hpIn⟩
    simpa [bareContacts] using hPos
  have hBareContacts : bareContacts G H u = 1 := by omega
  have hClique := noP_highs_missing_eight_low_spokes_form_clique
    hG hNo14 hH hLow hSpokes hAlpha hP hu hu8
  have hpNe : p ≠ u := by
    intro hEq
    subst p
    exact hEdge.1.ne rfl
  have hpMiss (x : Fin 67) (hx : x ∈ (lows H).filter (Bare G u)) :
      ¬ G.Adj p x := by
    intro hpx
    exact hEdge.2 ⟨x, (mem_filter.mp hx).2.1.symm, hpx.symm⟩
  have hNeighbors : H.filter (G.Adj u) = {p} := by
    apply Finset.ext
    intro q
    constructor
    · intro hq
      have hqH := (mem_filter.mp hq).1
      have huq := (mem_filter.mp hq).2
      have hqNeU : q ≠ u := huq.ne.symm
      by_cases hqp : q = p
      · simp [hqp]
      · have hqMiss (x : Fin 67) (hx : x ∈ (lows H).filter (Bare G u)) :
            ¬ G.Adj q x := by
          intro hqx
          exact (mem_filter.mp hx).2.2 ⟨q, huq.symm, hqx⟩
        let M := H.filter fun v => v ≠ u ∧
          ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj v x
        have hpM : p ∈ M := mem_filter.mpr ⟨hp, hpNe, hpMiss⟩
        have hqM : q ∈ M := mem_filter.mpr ⟨hqH, hqNeU, hqMiss⟩
        have hpq : p ≠ q := fun heq => hqp heq.symm
        have hpqAdj := hClique p hpM q hqM hpq
        exact False.elim (hEdge.2 ⟨q, huq.symm, hpqAdj.symm⟩)
    · intro hqp
      have hqp' : q = p := by simpa using hqp
      subst q
      exact mem_filter.mpr ⟨hp, hEdge.1⟩
  exact ⟨hBareContacts, hNeighbors⟩

/-- In the five-hub branch the bare graph on U has maximum degree one. Thus its
internal bare edges form a matching; a bare mixed edge contributes a leaf at
its U endpoint by the preceding theorem. -/
theorem noP_five_mixed_U_bare_edges_form_matching
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5) :
    ∀ u ∈ H.filter (fun y => spokes G H y = 8),
      bareContacts G (H.filter (fun y => spokes G H y = 8)) u ≤ 1 := by
  intro u hu
  have huH := (mem_filter.mp hu).1
  have hu8 := (mem_filter.mp hu).2
  have hUpper := noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes
    hAlpha hP huH hu8
  have hSub : (H.filter (fun y => spokes G H y = 8)).filter (Bare G u) ⊆
      H.filter (Bare G u) := filter_subset_filter _ (filter_subset _ _)
  have hCard := card_le_card hSub
  simpa [bareContacts] using hCard.trans hUpper

#print axioms noP_five_bare_mixed_endpoint_is_high_leaf
#print axioms noP_five_mixed_U_bare_edges_form_matching

end Erdos151.Order67.ThirteenHighThirteen
