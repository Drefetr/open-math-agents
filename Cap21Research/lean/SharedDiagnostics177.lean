import SharedDual
import LayerDiagnostics177

/-! The old obstructions are tested without fixing either count.
    Reuse the nested assignment on the diagonal. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Layers (Branch)
open Erdos151.PriceCheck.Paired.Live.Shared

def trigger11 (L : Profile) (U : Entries) :=
  sharedBase ⟨0,0⟩ (.trigger true 11) L U + sharedOver (.trigger true 11) L

private theorem triggerNecessary {b : Branch} {L : Profile} {U : Entries} {D : ℤ} {sharp : Bool}
    (h : jointShared b 177 D L U sharp) :
    D*(-6*(b.broad:ℤ)) ≤ trigger11 L U ∧ D*(10*(b.broad:ℤ)) ≤ (atEleven L U).1 := by
  have trig := sub_nonneg.mp (h.2 (.trigger true 11))
  have prev := sub_nonneg.mp (h.1.2 true .crossing)
  constructor
  · exact trig
  · exact prev

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem triggerData177 :
    (trigger11 Layers177Hosts Layers177Entries,(atEleven Layers177Hosts Layers177Entries).1) =
      (-214,356) ∧
    (trigger11 Delay177Hosts Delay177Entries,(atEleven Delay177Hosts Delay177Entries).1) =
      (-1438,1414) := by
  decide +kernel

theorem sharedRejected177 (b : Branch) (sharp : Bool) :
    ¬ jointShared b 177 10 Layers177Hosts Layers177Entries sharp ∧
    ¬ jointShared b 177 64 Delay177Hosts Delay177Entries sharp := by
  obtain ⟨x,y⟩ := triggerData177
  have a := congrArg Prod.fst x
  have b' := congrArg Prod.snd x
  have c := congrArg Prod.fst y
  have d := congrArg Prod.snd y
  simp only at a b' c d
  constructor <;> intro h <;> have := triggerNecessary h <;> omega

theorem nestedDiagonal177 (sharp : Bool) :
    jointShared ⟨3,3⟩ 177 12 Nested177Hosts Nested177Entries sharp ∧
    jointShared ⟨4,4⟩ 177 12 Nested177Hosts Nested177Entries sharp := by
  obtain ⟨stage,checks⟩ := nestedWitness177
  have old := Erdos151.Cap21.Paired.stageBoth177 checks.1.le stage sharp
  have a : sharedChecks ⟨3,3⟩ 12 Nested177Hosts Nested177Entries := by decide +kernel
  have b : sharedChecks ⟨4,4⟩ 12 Nested177Hosts Nested177Entries := by decide +kernel
  exact ⟨⟨⟨old,checks.balance (by decide) (by decide) (by decide)⟩,a.all⟩,
    ⟨⟨old,checks.balance (by decide) (by decide) (by decide)⟩,b.all⟩⟩

#print axioms triggerData177
#print axioms sharedRejected177
#print axioms nestedDiagonal177
end Erdos151.Cap21.Limit.LiveCell
