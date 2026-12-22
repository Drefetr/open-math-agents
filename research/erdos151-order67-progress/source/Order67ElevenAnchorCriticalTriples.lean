import Order67ElevenAnchorResidualCheck

/-! Precompute the triples that require a shared-anchor edge in the residue. -/
namespace Erdos151.Order67

open Finset

private def elevenSelectionEdges {z : Nat} (rows : Fin z → Nat) (D : Finset (Fin z)) :
    List (Fin z × Fin z) :=
  ((List.finRange z).product (List.finRange z)).filter fun p =>
    decide (p.1 ∈ D ∧ p.2 ∈ D ∧ (rows p.1).testBit p.2.val = true)

private theorem eleven_mem_selection_edges {z : Nat} (rows : Fin z → Nat)
    (D : Finset (Fin z)) (i j : Fin z) :
    (i, j) ∈ elevenSelectionEdges rows D ↔ i ∈ D ∧ j ∈ D ∧ (rows i).testBit j.val = true := by
  simp [elevenSelectionEdges]

private def elevenResidualWitness {z : Nat} (rows : Fin z → Nat) (p : Fin z × Fin z) : Bool :=
  elevenAnyFin z (fun w => (rows w).testBit p.1.val && (rows w).testBit p.2.val)

def elevenCriticalTriples {z : Nat} (rows : Fin z → Nat) : List (List (Fin z × Fin z)) :=
  (List.finRange (2 ^ z)).filterMap fun d =>
    let D := maskFinset (n := z) d.val
    let edges := elevenSelectionEdges rows D
    if decide (D.card = 3) && elevenLocalTriangleCheck rows D &&
        edges.all (elevenResidualWitness rows) then some edges
    else none

private def elevenCriticalShared {z : Nat} (anchor : Fin 11 → Nat) (p : Fin z × Fin z) : Bool :=
  elevenAnyFin 11 (fun b => (anchor b).testBit p.1.val && (anchor b).testBit p.2.val)

def elevenCriticalTriplesCheck {z : Nat} (triples : List (List (Fin z × Fin z)))
    (anchor : Fin 11 → Nat) : Bool :=
  triples.all (fun edges => edges.any (elevenCriticalShared anchor))

theorem eleven_critical_triples_of_residual_replacement {z : Nat} (rows : Fin z → Nat)
    (anchor : Fin 11 → Nat) (h : elevenResidualReplacementCheck rows anchor = true) :
    elevenCriticalTriplesCheck (elevenCriticalTriples rows) anchor = true := by
  apply List.all_eq_true.mpr
  intro edges hEdges
  obtain ⟨d, _, hd⟩ := List.mem_filterMap.mp hEdges
  let D := maskFinset (n := z) d.val
  let Es := elevenSelectionEdges rows D
  change (if decide (D.card = 3) && elevenLocalTriangleCheck rows D &&
    Es.all (elevenResidualWitness rows) then some Es else none) = some edges at hd
  split at hd
  next hGood =>
    simp only [Option.some.injEq] at hd
    subst edges
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hGood
    obtain ⟨⟨hCard, hTriangle⟩, hInternal⟩ := hGood
    by_contra hNot
    have hWitness :
        elevenLocalWitnessCheck rows anchor (fun i : Fin 0 => nomatch i) D = true := by
      apply (eleven_local_witness_check_iff rows anchor _ D).mpr
      intro i hi j hj hAdj
      have hm := (eleven_mem_selection_edges rows D i j).mpr ⟨hi, hj, hAdj⟩
      have hw := List.all_eq_true.mp hInternal (i, j) hm
      obtain ⟨w, hw⟩ := (eleven_any_fin_iff _ _).mp hw
      exact Or.inl ⟨w, (by simpa using hw)⟩
    have hBlocked : elevenResidualBlockedCheck rows anchor D = true := by
      apply (eleven_residual_blocked_check_iff rows anchor D).mpr
      intro b i hi j hj hAdj hb
      have hm := (eleven_mem_selection_edges rows D i j).mpr ⟨hi, hj, hAdj⟩
      apply hNot (List.any_eq_true.mpr ⟨(i, j), hm, ?_⟩)
      exact (eleven_any_fin_iff _ _).mpr ⟨b, by simp [hb.1, hb.2]⟩
    have hSmall := (eleven_all_fin_iff _ _).mp h d
    change (if elevenLocalTriangleCheck rows D &&
      elevenLocalWitnessCheck rows anchor (fun i : Fin 0 => nomatch i) D &&
      elevenResidualBlockedCheck rows anchor D then decide (D.card ≤ 2) else true) = true at hSmall
    simp [hTriangle, hWitness, hBlocked, hCard] at hSmall
  next => simp at hd

end Erdos151.Order67
