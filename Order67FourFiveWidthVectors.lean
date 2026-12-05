import Order67FourFiveWidthDual

/-! Enumerate crossing-width vectors with a bounded total and certify coverage of every physical root. -/
namespace Erdos151.Order67

open Finset

private def widthOffsets : (d : Nat) → Nat → List (Fin d → Nat)
  | 0, _ => [Fin.elim0]
  | d + 1, budget => (List.range (budget + 1)).flatMap fun k =>
      (widthOffsets d (budget - k)).map (Fin.cases k)

private theorem mem_widthOffsets (d budget : Nat) (w : Fin d → Nat)
    (hTotal : ∑ i, w i ≤ budget) : w ∈ widthOffsets d budget := by
  induction d generalizing budget with
  | zero =>
    exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ d ih =>
    rw [Fin.sum_univ_succ] at hTotal
    refine List.mem_flatMap.mpr ⟨w 0, List.mem_range.mpr (by omega), ?_⟩
    refine List.mem_map.mpr ⟨fun i : Fin d => w i.succ, ih _ _ (by omega), ?_⟩
    exact funext (Fin.cases rfl fun _ => rfl)

def fourFiveWidthVectors (s d budget : Nat) (neighbors : Array Nat) : List (Fin d → Nat) :=
  let lower (i : Fin d) := d - 1 - residualRootNeighborDegree d neighbors i.val
  let groups := ((List.finRange d).sublists.map List.toFinset).filter (fourFiveWidthIndependentCheck neighbors)
  if groups.any (fun P => decide (4 < P.card)) then []
  else ((widthOffsets d (budget - ∑ i, lower i)).map fun offset i => lower i + offset i).filter fun w =>
    groups.all fun P => decide (fourFiveWidthLowerFloor s d neighbors P ≤ ∑ i ∈ P, w i)

theorem four_five_width_vectors_complete {s d budget : Nat} {neighbors : Array Nat} {w : Fin d → Nat}
    (hModel : FourFiveRootWidthModel s d budget neighbors w) : w ∈ fourFiveWidthVectors s d budget neighbors := by
  let lower (i : Fin d) := d - 1 - residualRootNeighborDegree d neighbors i.val
  let offset (i : Fin d) := w i - lower i
  have hAt (i : Fin d) : lower i + offset i = w i :=
    Nat.add_sub_of_le (hModel.rowLower i)
  have hSum := sum_congr (rfl : (univ : Finset (Fin d)) = univ) (fun i _ => hAt i)
  rw [sum_add_distrib] at hSum
  have hTotal := hModel.total
  change ((univ : Finset (Fin d)).sum w) ≤ budget at hTotal
  have hOffsets : (∑ i, offset i) ≤ budget - ∑ i, lower i := by omega
  unfold fourFiveWidthVectors
  dsimp only
  split
  · rename_i hAny
    obtain ⟨P, hMem, hLarge⟩ := List.any_eq_true.mp hAny
    have hInd := four_five_width_independent_of_check (List.mem_filter.mp hMem).2
    have hSmall := hModel.independenceBound P hInd
    have := of_decide_eq_true hLarge
    omega
  · refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨offset, mem_widthOffsets d _ offset hOffsets, funext hAt⟩, ?_⟩
    exact List.all_eq_true.mpr fun P hMem => decide_eq_true
      (four_five_width_floor_of_check hModel (List.mem_filter.mp hMem).2)

end Erdos151.Order67
