import MaxLookup

/-! The finite list of branch/count pairs. The proofs of membership and
    uniqueness use the range for each branch, so only the short table of
    maxima needs numerical evaluation. -/
namespace Erdos151.Cap21.Paired
open Erdos151.PriceCheck.Paired.Live
open Layers (Branch)
open Fork (Support)

def spectrumRows (t : Support × Branch) :=
  (List.range (maxCrossing t.1 t.2 + 1)).map fun X => (t,X)

def spectrumTable := retainedBranches.flatMap spectrumRows

theorem spectrumLookup177 (f : Support) (b : Branch) (X : ℕ) :
    ((f,b),X) ∈ spectrumTable ↔ b.valid 35 ∧ retained f b ∧ X ≤ maxCrossing f b := by
  simp [spectrumTable,spectrumRows,mem_retained,and_assoc]

set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem spectrumGrid177 :
    retainedBranches.Nodup ∧
    (retainedBranches.map fun t => maxCrossing t.1 t.2 + 1).sum = 2271 ∧
    (Fork.choices.map fun f => ((retainedBranches.filter fun t => t.1 == f).map
      fun t => maxCrossing t.1 t.2 + 1).sum) = [238,249,862,922] := by
  decide +kernel

theorem spectrumSize177 : spectrumTable.Nodup ∧ spectrumTable.length = 2271 := by
  constructor
  · apply List.nodup_flatMap.mpr
    constructor
    · intro t _
      exact List.nodup_range.map (fun _ _ e => congrArg Prod.snd e)
    · apply (List.nodup_iff_pairwise_ne.mp spectrumGrid177.1).imp
      intro t u ne
      apply List.disjoint_iff_ne.mpr
      intro v hv w hw eq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
      exact ne (congrArg Prod.fst eq)
  · simpa only [spectrumTable,List.length_flatMap,List.map_map,Function.comp_def,
      spectrumRows,List.length_map,List.length_range] using spectrumGrid177.2.1

#print axioms spectrumLookup177
#print axioms spectrumGrid177
#print axioms spectrumSize177
end Erdos151.Cap21.Paired
