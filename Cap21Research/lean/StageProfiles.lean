import StagePrices
import Nine177

/-! The two selectors use the same attached rows and the same slack. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Stage
open Erdos151.PriceCheck.Paired.Live.Nine (selectedSize selectedLoss selectedExcess selectedBoundary)

def stageBalance (auto : Bool) (L : Profile) (U : Entries) : ℤ :=
  tally L U (gain auto) + 10*(jointSeven L (tags U)).slack2

def jointStage (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) : Prop :=
  jointNine n D L U sharp ∧ ∀ b, 0 ≤ stageBalance b L U

instance (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) :
    Decidable (jointStage n D L U sharp) := by
  unfold jointStage
  infer_instance

/-- Numerators for the size, F, B, S and twice the missed contacts. -/
def stageTotals (auto : Bool) (L : Profile) (U : Entries) :=
  let f := chosen auto
  (tally L U (selectedSize f), tally L U (selectedLoss f),
   tally L U (selectedBoundary f), tally L U (selectedExcess f), (jointSeven L (tags U)).slack2)

def stageTest (auto : Bool) (L : Profile) (U : Entries) (lhs rhs : ℤ) : Prop :=
  let (n,f,b,s,z) := stageTotals auto L U
  9*f = lhs ∧ 6*n + b + 9*s + 5*z = rhs ∧ stageBalance auto L U = 2*(rhs-lhs)

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem stageAudit177 (auto : Bool) :
    stageTotals auto Nine177Hosts Nine177Entries = (234,215,60,37,0) ∧
    stageTotals auto NineSix177Hosts NineSix177Entries = (234,266,72,50,0) ∧
    stageTotals auto NineFifths177Hosts NineFifths177Entries = (195,163,60,13,0) ∧
    stageTest auto Nine177Hosts Nine177Entries 1935 1797 ∧
    stageTest auto NineSix177Hosts NineSix177Entries 2394 1926 ∧
    stageTest auto NineFifths177Hosts NineFifths177Entries 1467 1347 := by
  unfold stageTest
  cases auto <;> decide +kernel

theorem stageRejects177 (sharp : Bool) :
    ¬ jointStage 177 6 Nine177Hosts Nine177Entries sharp ∧
    ¬ jointStage 177 6 NineSix177Hosts NineSix177Entries sharp ∧
    ¬ jointStage 177 5 NineFifths177Hosts NineFifths177Entries sharp := by
  obtain ⟨_,_,_,a,b,c⟩ := stageAudit177 false
  have ha : stageBalance false Nine177Hosts Nine177Entries = 2*(1797-1935) := a.2.2
  have hb : stageBalance false NineSix177Hosts NineSix177Entries = 2*(1926-2394) := b.2.2
  have hc : stageBalance false NineFifths177Hosts NineFifths177Entries = 2*(1347-1467) := c.2.2
  refine ⟨?_,?_,?_⟩ <;> intro h <;> have := h.2 false <;> omega

#print axioms stageAudit177
#print axioms stageRejects177
end Erdos151.Cap21.Limit.LiveCell
