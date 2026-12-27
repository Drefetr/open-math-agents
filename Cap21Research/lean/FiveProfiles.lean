import Exits177
import FivePrices

/-! Use the same host multiplicities and attached pairs for every
    threshold of both crossing inequalities. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Initial (Threshold)
open Erdos151.PriceCheck.Paired.Live.Five (gain overflow)
open Erdos151.PriceCheck.Paired.Live.Components (lost boundary)

def fiveOverflow (r : Threshold) (L : Profile) :=
  ws L fun y => if y.gone then overflow r y.e else 0

def fiveBalance (r : Threshold) (L : Profile) (U : Entries) : ℤ :=
  tally L U (gain r) + ((r.val:ℤ)+5)*(jointSeven L (tags U)).slack2 + fiveOverflow r L

def jointFive (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) : Prop :=
  jointExits n D L U sharp ∧ ∀ r : Threshold, 0 ≤ fiveBalance r L U

instance (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) :
    Decidable (jointFive n D L U sharp) := by
  unfold jointFive
  infer_instance

def fiveTest (L : Profile) (U : Entries) (lhs rhs : ℤ) : Prop :=
  5*tally L U lost = lhs ∧
  11*tally L U boundary + 8*(jointSeven L (tags U)).slack2 + 5*overflowSum 11 L = rhs ∧
  fiveBalance 11 L U = 2*(rhs-lhs)

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem fiveAudit177 :
    fiveTest Exit177Hosts Exit177Entries 485 405 ∧
    fiveTest ExitSix177Hosts ExitSix177Entries 495 405 := by
  unfold fiveTest
  decide +kernel

theorem fiveRejects177 (sharp : Bool) :
    ¬ jointFive 177 4 Exit177Hosts Exit177Entries sharp ∧
    ¬ jointFive 177 4 ExitSix177Hosts ExitSix177Entries sharp := by
  obtain ⟨⟨_,_,a⟩,⟨_,_,b⟩⟩ := fiveAudit177
  constructor <;> intro h <;> have := h.2 11 <;> omega

#print axioms fiveAudit177
#print axioms fiveRejects177
end Erdos151.Cap21.Limit.LiveCell
