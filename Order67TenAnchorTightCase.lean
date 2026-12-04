import Order67TenAnchorLinkCaps
import Order67TenAnchorSizeTwoPairs
import Order67TenAnchorTightBudget
import Order67TenAnchorTightLinks
import Order67TenAnchorTightReplay

/-! Exclude the twelve-vertex ten-anchor row with two size-two and eight size-three groups. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor Std.Tactic.BVDecide.LRAT

open Classical in
/-- The two size-two groups and eight size-three groups force six ordinary
unique vertices incident to ambient bare edges in the tight residue. -/
theorem ten_anchor_tight_case_excluded_of_bare_bound {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 12)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 26)
    (hGroups : ∀ a ∈ I, (privateGroup (G := G) I a).card = 2 ∨ (privateGroup (G := G) I a).card = 3)
    (hTwo : (I.filter fun a => (privateGroup (G := G) I a).card = 2).card = 2)
    (hBound : TenResidueBareBound) : False := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I
  let Q := ordinaryUnique (G := G) I R
  let p := fun a => (P a).card
  let q := fun a => (Q a).card
  let C := crossContacts (G := G) I R
  let D := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  change R.card = 12 at hR
  change (G.induce (R : Set (Fin 67))).edgeFinset.card = 26 at hEdges
  have hLower := (ordinary_residue_contacts hLocal).2
  change 2 * R.card ≤ D + ∑ a ∈ I, q a at hLower
  rw [hR] at hLower
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget : D + (∑ a ∈ I, C a) ≤ 104 := by
    have h := residue_degree_budget_counting (I := I) hDegree
    change (∑ x ∈ R, (R.filter (G.Adj x)).card) + D + (∑ a ∈ I, C a) ≤ 13 * R.card at h
    rw [residue_internal_degree_sum, hR, hEdges] at h
    omega
  have hQThree (a : Fin 67) (ha : a ∈ I) (hp : p a = 3) : q a ≤ 1 := by
    have h := ten_anchor_link_independent_budget (J := ∅) hG hNo14 hI hSize ha (empty_subset _)
      (by simp [SimpleGraph.isIndepSet_iff])
    change (∅ : Finset (Fin 67)).card + p a + q a ≤ 4 at h
    simp only [card_empty, zero_add] at h
    omega
  have hCost (a : Fin 67) (ha : a ∈ I) : (if p a = 2 then 4 else 9) + q a +
      (if p a = 2 ∧ 0 < q a then 1 else 0) ≤ C a := by
    rcases hGroups a ha with h2 | h3
    · change p a = 2 at h2
      rw [h2]
      have hQ : q a ≤ 2 := ten_anchor_unique_le_two hG hLocal ha
      interval_cases hQa : q a
      · have hc := ten_anchor_size_two_baseline_cross_cost hG hNo14 hI hSize ha h2
        change R.card - 8 ≤ C a at hc
        simpa [hR] using hc
      · have hPos : 0 < (Q a).card := by change 0 < q a; omega
        obtain ⟨x, hx⟩ := card_pos.mp hPos
        have hc := ten_anchor_size_two_unique_cross_cost hG hNo14 hI hSize ha h2 hx
        change R.card - 6 ≤ C a at hc
        simpa [hR] using hc
      · have hMany : 1 < (Q a).card := by change 1 < q a; omega
        obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp hMany
        have hc := ten_anchor_size_two_two_uniques_cross_cost hG hNo14 hI hLocal hSize ha h2 hx hy hne
        change R.card - 5 ≤ C a at hc
        simpa [hR] using hc
    · change p a = 3 at h3
      have hQ := hQThree a ha h3
      have hc := ten_anchor_size_three_cross_cost hG hNo14 hI hSize ha h3
      change R.card - (if q a = 0 then 3 else 2) ≤ C a at hc
      rw [h3]
      interval_cases hQa : q a <;> simpa [hR, hQa] using hc
  obtain ⟨hOrdEq, hEach⟩ := ten_anchor_tight_cross_equalities I p q C hSize hTwo (by omega : 24 ≤ D + ∑ a ∈ I, q a)
    hBudget hCost
  have hEachOrd := ten_anchor_exact_ordinary_contacts_le_two hLocal (by
    change D + (∑ a ∈ I, q a) = 2 * R.card
    rw [hR]
    exact hOrdEq)
  have hLink (a : Fin 67) (ha : a ∈ I) : (R.filter (G.Adj a)).card ≤ if p a = 2 then 5 else 1 := by
    rcases hGroups a ha with h2 | h3
    · change p a = 2 at h2
      have hQzero := (hEach a ha).2 h2
      have h := ten_anchor_link_le_unique_add_five hG hNo14 hI hSize ha (by change 2 ≤ p a + q a; omega)
      change (R.filter (G.Adj a)).card ≤ q a + 5 at h
      simpa [h2, hQzero] using h
    · change p a = 3 at h3
      rw [h3]
      by_cases hQzero : q a = 0
      · have hC := (hEach a ha).1
        have hC9 : C a = 9 := by simpa [h3, hQzero] using hC
        exact ten_anchor_size_three_tight_link_le_one hG hNo14 hI hSize ha h3 hR hC9 hEachOrd
      · have hQ := hQThree a ha h3
        have h := ten_anchor_link_le_unique hG hNo14 hI hSize ha (by change 4 ≤ p a + q a; omega)
        change (R.filter (G.Adj a)).card ≤ q a at h
        simpa using h.trans hQ
  have hOther : (I.filter (fun a => p a ≠ 2)).card = 8 := by
    have h := card_filter_add_card_filter_not (s := I) (fun a => p a = 2)
    change (I.filter (fun a => p a = 2)).card = 2 at hTwo
    rw [hTwo, hSize] at h
    change 2 + (I.filter (fun a => p a ≠ 2)).card = 10 at h
    omega
  have hD : D ≤ 18 := by
    have hSum := sum_le_sum hLink
    change (I.filter (fun a => p a = 2)).card = 2 at hTwo
    rw [sum_ite, sum_const, sum_const, hTwo, hOther] at hSum
    rw [show D = ∑ a ∈ I, (R.filter (G.Adj a)).card from ten_anchor_sum_ordinary_links I R]
    exact hSum
  let U := R.filter fun x => (ordinaryNeighbors (G := G) I x).card = 1
  have hU : U ⊆ R := filter_subset _ _
  have hUCard : U.card = ∑ a ∈ I, q a := (ordinaryUnique_card_sum I R).symm
  have hSix : 6 ≤ U.card := by omega
  have hBare (x : Fin 67) (hx : x ∈ U) : ∃ y ∈ R, Bare G x y := by
    obtain ⟨hxR, hOne⟩ := mem_filter.mp hx
    obtain ⟨a, hA⟩ := card_eq_one.mp hOne
    have haN : a ∈ ordinaryNeighbors (G := G) I x := by rw [hA]; simp
    have ha := (mem_ordinaryNeighbors.mp haN).1
    have hxQ : x ∈ Q a := mem_filter.mpr ⟨hxR, hA⟩
    have hQpos : 0 < q a := card_pos.mpr ⟨x, hxQ⟩
    have hp3 : p a = 3 := (hGroups a ha).resolve_left (fun h => (Nat.ne_of_gt hQpos) ((hEach a ha).2 h))
    have hC10 : C a = 10 := by
      have hQ := hQThree a ha hp3
      have hC := (hEach a ha).1
      rw [hp3, if_neg (by decide : (3 : Nat) ≠ 2)] at hC
      omega
    exact ten_anchor_size_three_tight_unique_has_bare_partner hNo14 hI hSize ha hp3 hR hC10 hxQ
  exact ten_anchor_twelve_residue_excluded_of_bare_bound hG hNo14 hI hSize hR hEdges
    hU hSix hBare hBound

open Classical in
theorem ten_anchor_tight_case_excluded_of_checked_traces {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 12)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 26)
    (hGroups : ∀ a ∈ I, (privateGroup (G := G) I a).card = 2 ∨ (privateGroup (G := G) I a).card = 3)
    (hTwo : (I.filter fun a => (privateGroup (G := G) I a).card = 2).card = 2)
    (traces : Bool → Nat → Array IntAction)
    (hChecked : ∀ paths code, code ∈ tenResidueBaseCodes paths →
      check (traces paths code) (TenResidueFormula.fixedBaseFormula paths (residueBaseAdj code))) : False :=
  ten_anchor_tight_case_excluded_of_bare_bound hG hNo14 hI hLocal hSize hR hEdges hGroups hTwo
    (ten_residue_bare_bound_of_checked_traces traces hChecked)

end Erdos151.Order67
