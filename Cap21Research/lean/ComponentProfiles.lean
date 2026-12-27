import ComponentTrial
import Excess177

/-! Use the original attached degree pairs, labels and deleted hosts.
    Multiplying by two keeps the slack in its original units. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Components

def overflowSum (r : Threshold) (L : Profile) := ws L fun y => if y.gone then overflow r y.e else 0

def componentBalance (r : Threshold) (L : Profile) (U : Entries) : ℤ :=
  2*tally L U (gain r) + (19+(coeff r:ℤ))*(jointSeven L (tags U)).slack2 + 38*overflowSum r L

def jointComponents (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) : Prop :=
  jointExcess n D L U sharp ∧ ∀ r : Threshold, 0 ≤ componentBalance r L U

instance (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) :
    Decidable (jointComponents n D L U sharp) := by
  unfold jointComponents
  infer_instance

def componentTotals (L : Profile) (U : Entries) :=
  (tally L U units, tally L U lost, tally L U boundary,
   (jointSeven L (tags U)).slack2, overflowSum 14 L)

def rejected (L : Profile) (U : Entries) (lhs rhs : ℤ) : Prop :=
  19*tally L U lost = lhs ∧
  28*tally L U units + 140*tally L U boundary + 89*(jointSeven L (tags U)).slack2 +
    38*overflowSum 14 L = 2*rhs ∧ componentBalance 14 L U = 2*(rhs-lhs) ∧ rhs < lhs

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem componentAudit177 :
    rejected Excess177Hosts Excess177Entries 2869 2838 ∧
    rejected ExcessSix177Hosts ExcessSix177Entries 2926 2184 ∧
    rejected ExcessSlack177Hosts ExcessSlack177Entries 2945 2749 ∧
    rejected ExcessNext177Hosts ExcessNext177Entries 2888 2408 ∧
    rejected ExcessHigh177Hosts ExcessHigh177Entries 2926 2184 := by
  unfold rejected
  decide +kernel

theorem rejected.fails {L : Profile} {U : Entries} {lhs rhs : ℤ}
    (h : rejected L U lhs rhs) (sharp : Bool) : ¬ jointComponents 177 4 L U sharp := by
  intro ok
  have := ok.2 14
  obtain ⟨_,_,eq,lt⟩ := h
  omega

theorem componentRejects177 (sharp : Bool) :
    ¬ jointComponents 177 4 Excess177Hosts Excess177Entries sharp ∧
    ¬ jointComponents 177 4 ExcessSix177Hosts ExcessSix177Entries sharp ∧
    ¬ jointComponents 177 4 ExcessSlack177Hosts ExcessSlack177Entries sharp ∧
    ¬ jointComponents 177 4 ExcessNext177Hosts ExcessNext177Entries sharp ∧
    ¬ jointComponents 177 4 ExcessHigh177Hosts ExcessHigh177Entries sharp := by
  obtain ⟨a,b,c,d,e⟩ := componentAudit177
  exact ⟨a.fails sharp,b.fails sharp,c.fails sharp,d.fails sharp,e.fails sharp⟩

#print axioms componentAudit177
#print axioms componentRejects177
end Erdos151.Cap21.Limit.LiveCell
