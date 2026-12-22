import Order67FourFiveEighteenEdge48RootSelection
import Order67FourFiveEighteenCNF

/-! Normalize the actual crossing widths by a relabeling of the five-cycle. -/
namespace Erdos151.Order67

open Finset SimpleGraph

private def eighteenCycleLabelings : List (Array (Fin 5)) := [
  #[0, 1, 3, 4, 2], #[1, 3, 4, 2, 0], #[3, 4, 2, 0, 1], #[4, 2, 0, 1, 3], #[2, 0, 1, 3, 4],
  #[0, 2, 4, 3, 1], #[1, 0, 2, 4, 3], #[3, 1, 0, 2, 4], #[4, 3, 1, 0, 2], #[2, 4, 3, 1, 0]]

private def eighteenCycleRelabel (p : Array (Fin 5)) (i : Fin 5) : Fin 5 := p[i.val]?.getD 0

private theorem eighteenCycleLabelings_checked : ∀ p ∈ eighteenCycleLabelings,
    (∀ i j : Fin 5, eighteenCycleRelabel p i = eighteenCycleRelabel p j → i = j) ∧
    (∀ i j : Fin 5,
      (atlasGraphOfRows eighteenEdge48CycleRows).Adj (eighteenCycleRelabel p i) (eighteenCycleRelabel p j) ↔
      (atlasGraphOfRows eighteenCutCycle).Adj i j) := by
  decide +kernel

private def eighteenWidthsUnder (p : Array (Fin 5)) (extra : Fin 5 → Fin 3) : List Nat :=
  (List.finRange 5).map fun i => 2 + (extra (eighteenCycleRelabel p i)).val

set_option maxRecDepth 10000 in
private theorem eighteenWidthOrbits_checked : ∀ extra : Fin 5 → Fin 3,
    (∑ i : Fin 5, (extra i).val) = 2 →
    eighteenCycleLabelings.any (fun p => eighteenCutWidths.contains (eighteenWidthsUnder p extra)) = true := by
  decide +kernel

open Classical in
/-- A physical labeling of the five-cycle can be reindexed to realize one
of the three exact row profiles used by the cut formulas. -/
theorem four_five_eighteen_normalize_cycle_widths {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (v : Fin 18) (eN : Fin 5 ↪ Fin 18) (hMap : univ.map eN = G.neighborFinset v)
    (hAdj : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows eighteenEdge48CycleRows).Adj i j)
    (hLow : ∀ i, 2 ≤ ((Gᶜ.neighborFinset v).filter (G.Adj (eN i))).card)
    (hTotal : (∑ i : Fin 5, ((Gᶜ.neighborFinset v).filter (G.Adj (eN i))).card) = 12) :
    ∃ widths ∈ eighteenCutWidths, ∃ f : Fin 5 ↪ Fin 18,
      univ.map f = G.neighborFinset v ∧
      (∀ i j, G.Adj (f i) (f j) ↔ (atlasGraphOfRows eighteenCutCycle).Adj i j) ∧
      (∀ i, ((Gᶜ.neighborFinset v).filter (G.Adj (f i))).card = widths[i.val]?.getD 0) := by
  let w (i : Fin 5) := ((Gᶜ.neighborFinset v).filter (G.Adj (eN i))).card
  change (∑ i : Fin 5, w i) = 12 at hTotal
  have hHigh (i : Fin 5) : w i ≤ 4 := by
    have hi : i ∈ (univ : Finset (Fin 5)) := mem_univ _
    have hRemaining := sum_le_sum (s := (univ : Finset (Fin 5)).erase i) (fun j _ => hLow j)
    change (∑ _j ∈ (univ : Finset (Fin 5)).erase i, (2 : Nat)) ≤
      ∑ j ∈ (univ : Finset (Fin 5)).erase i, w j at hRemaining
    rw [sum_const, smul_eq_mul, card_erase_of_mem hi, card_univ, Fintype.card_fin] at hRemaining
    have hSplit := sum_erase_add (s := (univ : Finset (Fin 5))) w hi
    omega
  let extra (i : Fin 5) : Fin 3 := ⟨w i - 2, by have := hHigh i; omega⟩
  have hExact (i : Fin 5) : 2 + (extra i).val = w i := by
    have h := hLow i
    change 2 ≤ w i at h
    change 2 + (w i - 2) = w i
    omega
  have hSum : (∑ i : Fin 5, (extra i).val) = 2 := by
    have h := sum_congr (rfl : (univ : Finset (Fin 5)) = univ) (fun i _ => hExact i)
    rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin, hTotal] at h
    omega
  obtain ⟨p, hp, hWidth⟩ := List.any_eq_true.mp (eighteenWidthOrbits_checked extra hSum)
  obtain ⟨hOne, hIso⟩ := eighteenCycleLabelings_checked p hp
  have hInj : Function.Injective (eighteenCycleRelabel p) := fun {_ _} h => hOne _ _ h
  let perm : Fin 5 ≃ Fin 5 := Equiv.ofBijective (eighteenCycleRelabel p)
    ⟨hInj, Finite.surjective_of_injective hInj⟩
  let f := perm.toEmbedding.trans eN
  let widths := eighteenWidthsUnder p extra
  refine ⟨widths, List.contains_iff_mem.mp hWidth, f, ?_, ?_, ?_⟩
  · have hUniv : (univ : Finset (Fin 5)).map perm.toEmbedding = univ := by
      ext i
      simp only [mem_map, mem_univ, true_and, iff_true]
      exact perm.surjective i
    rw [show f = perm.toEmbedding.trans eN from rfl, ← Finset.map_map, hUniv, hMap]
  · intro i j
    exact (hAdj (perm i) (perm j)).trans (hIso i j)
  · intro i
    have hi : i.val < widths.length := by simp [widths, eighteenWidthsUnder]
    rw [List.getElem?_eq_getElem hi]
    change w (eighteenCycleRelabel p i) = _
    simp [widths, eighteenWidthsUnder, hExact]

open Classical in
/-- The tight order-eighteen cut with the fixed cycle and one of the three
exact crossing-width profiles. -/
theorem four_five_eighteen_edge48_normalized_root {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card = 48) :
    ∃ v : Fin 18, G.degree v = 5 ∧
      let S := Gᶜ.neighborFinset v
      S.card = 12 ∧ (G.induce (S : Set (Fin 18))).edgeFinset.card = 26 ∧
      ∃ widths ∈ eighteenCutWidths, ∃ f : Fin 5 ↪ Fin 18,
        univ.map f = G.neighborFinset v ∧
        (∀ i j, G.Adj (f i) (f j) ↔ (atlasGraphOfRows eighteenCutCycle).Adj i j) ∧
        (∀ i, (S.filter (G.Adj (f i))).card = widths[i.val]?.getD 0) := by
  obtain ⟨v, hv, hS, hEdgesS, eN, hMap, hAdj, hLow, hTotal⟩ :=
    four_five_eighteen_edge48_cycle_root hG hGc hEdges
  exact ⟨v, hv, hS, hEdgesS, four_five_eighteen_normalize_cycle_widths v eN hMap hAdj hLow hTotal⟩

end Erdos151.Order67
