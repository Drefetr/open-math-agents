import SevenProfiles
import EdgeDenominators178

/-! Two tight profiles at order 178, and the two earlier profiles
    with strictly positive marked slack. Counts use numerator units. -/
namespace Erdos151.Cap21.Limit
open Finset Erdos151.Adaptive Erdos151.Adaptive.Trial
open Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand

set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Twice the marked slack, bare crossing, outside deficit, full
    deficit, and the sum of the per-vertex ceilings. -/
theorem sevenData178 :
    jointSeven EdgeUnit178Hosts EdgeUnit178Tags = ⟨0,0,37,181,100⟩ ∧
    jointSeven EdgeHalf178Hosts EdgeHalf178Tags = ⟨0,4,70,366,218⟩ := by decide +kernel

theorem sevenFails178 :
    ¬ (jointSeven EdgeUnit178Hosts EdgeUnit178Tags).Fits ∧
    ¬ (jointSeven EdgeHalf178Hosts EdgeHalf178Tags).Fits := by
  obtain ⟨ru,pu,rh,ph⟩ := edgePayment178
  rw [sevenEquality EdgeUnit178Joint.1 pu ru,sevenEquality EdgeHalf178Joint.1 ph rh,
    sevenData178.1,sevenData178.2]
  decide +kernel

/-- Both assignments pass the old predicate and fail the new one.
    For each, the first tagged row alone needs 31 but supplies 28. -/
theorem sevenRejects178 :
    (jointWithEdges 178 1 EdgeUnit178Hosts EdgeUnit178Tags ∧
      ¬ jointWithSeven 178 1 EdgeUnit178Hosts EdgeUnit178Tags) ∧
    (jointWithEdges 178 2 EdgeHalf178Hosts EdgeHalf178Tags ∧
      ¬ jointWithSeven 178 2 EdgeHalf178Hosts EdgeHalf178Tags) := by
  obtain ⟨ru,pu,rh,ph⟩ := edgePayment178
  refine ⟨⟨EdgeUnit178Joint,?_⟩,⟨EdgeHalf178Joint,?_⟩⟩
  · intro h
    have bad := sevenPair (a := ⟨6,0,14,14⟩) (c := 6) (x := ⟨8,13,1,8,true⟩)
      h pu ru (List.Mem.head _) rfl
    exact (by decide : ¬ (31 : ℤ) ≤ 14 + 14) bad
  · intro h
    have bad := sevenPair (a := ⟨4,0,14,14⟩) (c := 4) (x := ⟨8,13,1,8,true⟩)
      h ph rh (List.Mem.head _) rfl
    exact (by decide : ¬ (31 : ℤ) ≤ 14 + 14) bad

/-- No actual deletion series on a K₄-free graph can match either
    five-tuple, even after positive rescaling on both sides. -/
theorem noSevenMatch178 {n C q k : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)}
    {T : Finset (Fin n)} {z : Fin n} {D : Fin n → Finset (Fin n)}
    (h4 : G.CliqueFree 4) (s : Series C q β G T z D univ k p) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let t := record G T z D (fun i => graphDegree (side (untrimmed good) i))
    ¬ (jointSeven EdgeUnit178Hosts EdgeUnit178Tags).Matches t.seven ∧
    ¬ (jointSeven EdgeHalf178Hosts EdgeHalf178Tags).Matches t.seven := by
  have valid := seven_record h4 s good
  exact ⟨fun h => sevenFails178.1 (h.fits valid),fun h => sevenFails178.2 (h.fits valid)⟩

theorem sevenPositiveSlack :
    jointSeven pairs174 tags174 = ⟨70,13,144,237,126⟩ ∧
    jointSeven pairs175 tags175 = ⟨24,11,60,222,123⟩ ∧
    ¬ (jointSeven pairs174 tags174).Fits ∧ ¬ (jointSeven pairs175 tags175).Fits := by
  decide +kernel

#print axioms sevenData178
#print axioms sevenFails178
#print axioms sevenRejects178
#print axioms noSevenMatch178
#print axioms sevenPositiveSlack
end Erdos151.Cap21.Limit
