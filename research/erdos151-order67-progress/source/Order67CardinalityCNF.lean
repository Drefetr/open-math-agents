import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sublists
import Std.Sat.CNF

/-! A cardinality encoding for finite groups of Boolean variables. -/

namespace Erdos151.Order67

open Finset Std.Sat

/-- For each subset of size `k + 1`, require some variable in the subset
to take the opposite polarity. -/
def atMostFormula (vars : Finset Nat) (polarity : Bool) (k : Nat) : CNF Nat :=
  ⟨(vars.sort.sublistsLen (k + 1)).toArray.map fun block =>
    block.map fun v => (v, !polarity)⟩

theorem atMostFormula_sat_iff (vars : Finset Nat) (polarity : Bool) (k : Nat)
    (assignment : Nat → Bool) :
    (atMostFormula vars polarity k).Sat assignment ↔
      (vars.filter (fun v => assignment v = polarity)).card ≤ k := by
  have eval :
      (atMostFormula vars polarity k).Sat assignment ↔
        ∀ block ∈ vars.sort.sublistsLen (k + 1), ∃ v ∈ block, assignment v = !polarity := by
    simp [-Array.all_eq_true, atMostFormula, CNF.Sat, CNF.eval, CNF.Clause.eval,
      List.any_map, List.any_eq_true]
  rw [eval]
  let hits := vars.filter (fun v => assignment v = polarity)
  change (∀ block ∈ vars.sort.sublistsLen (k + 1), ∃ v ∈ block, assignment v = !polarity) ↔
    hits.card ≤ k
  constructor
  · intro hSat
    by_contra hBound
    let selected := vars.sort.filter (fun v => assignment v == polarity)
    have hFinset : selected.toFinset = hits := by
      ext v
      simp [selected, hits]
    have hNodup : selected.Nodup := vars.sort_nodup _ |>.filter _
    have hLength := List.toFinset_card_of_nodup hNodup
    rw [hFinset] at hLength
    let block := selected.take (k + 1)
    have hBlock : block ∈ vars.sort.sublistsLen (k + 1) := by
      rw [List.mem_sublistsLen]
      exact ⟨(List.take_sublist _ _).trans List.filter_sublist,
        List.length_take_of_le (by omega)⟩
    obtain ⟨v, hv, hFalse⟩ := hSat block hBlock
    have hMem := (List.take_sublist (k + 1) selected).subset hv
    have hTrue : assignment v = polarity := by simpa [selected] using (List.mem_filter.mp hMem).2
    cases polarity <;> simp_all
  · intro hBound block hBlock
    obtain ⟨hSub, hLength⟩ := List.mem_sublistsLen.mp hBlock
    by_contra hWitness
    have hHits : block.toFinset ⊆ hits := by
      intro v hv
      have hMem := List.mem_toFinset.mp hv
      refine mem_filter.mpr ⟨by simpa using hSub.subset hMem, ?_⟩
      have hNot := fun h => hWitness ⟨v, hMem, h⟩
      cases hvVal : assignment v <;> cases polarity <;> simp_all
    have hCard := List.toFinset_card_of_nodup ((vars.sort_nodup _).sublist hSub)
    have hLe := card_le_card hHits
    omega

end Erdos151.Order67
