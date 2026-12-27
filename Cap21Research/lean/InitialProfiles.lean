import Component177
import InitialPrices

/-! Test both the link endpoint count and the four extra crossings
    on the same attached rows, including the entire deletion sequence. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Initial
open Erdos151.PriceCheck.Paired.Live.Components (units lost boundary)

def linkBalance (L : Profile) (U : Entries) : ℤ :=
  tally L U gain + 5*(jointSeven L (tags U)).slack2

def crossOverflow (r : Threshold) (L : Profile) :=
  ws L fun y => if y.gone then crossOver r y.e else 0

def crossBalance (r : Threshold) (L : Profile) (U : Entries) : ℤ :=
  tally L U (crossingGain r) + ((r.val:ℤ)+4)*(jointSeven L (tags U)).slack2 + crossOverflow r L

def jointExits (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) : Prop :=
  jointComponents n D L U sharp ∧ 0 ≤ linkBalance L U ∧ ∀ r : Threshold, 0 ≤ crossBalance r L U

instance (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) :
    Decidable (jointExits n D L U sharp) := by
  unfold jointExits
  infer_instance

def exitsRejected (L : Profile) (U : Entries) (l r a b c d : ℤ) : Prop :=
  9*tally L U lost = l ∧
  6*tally L U units + tally L U boundary + 5*(jointSeven L (tags U)).slack2 = r ∧
  3*tally L U lost = a ∧
  28*tally L U boundary + 17*(jointSeven L (tags U)).slack2 + 6*overflowSum 14 L = 2*b ∧
  4*tally L U lost = c ∧
  14*tally L U boundary + 9*(jointSeven L (tags U)).slack2 + 4*overflowSum 14 L = d ∧
  linkBalance L U = r-l ∧ crossBalance 14 L U = 2*(d-c) ∧ r < l ∧ b < a ∧ d < c

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem exitsAudit177 :
    exitsRejected Component177Hosts Component177Entries 1368 932 456 196 608 196 ∧
    exitsRejected ComponentSix177Hosts ComponentSix177Entries 1377 949 459 311 612 312 ∧
    exitsRejected ComponentHigh177Hosts ComponentHigh177Entries 1386 958 462 230 616 232 := by
  unfold exitsRejected
  decide +kernel

theorem exitsRejected.fails {L : Profile} {U : Entries} {l r a b c d : ℤ}
    (h : exitsRejected L U l r a b c d) (sharp : Bool) : ¬ jointExits 177 4 L U sharp := by
  intro ok
  have := ok.2.2 14
  obtain ⟨_,_,_,_,_,_,_,eq,_,_,lt⟩ := h
  omega

theorem exitsRejects177 (sharp : Bool) :
    ¬ jointExits 177 4 Component177Hosts Component177Entries sharp ∧
    ¬ jointExits 177 4 ComponentSix177Hosts ComponentSix177Entries sharp ∧
    ¬ jointExits 177 4 ComponentHigh177Hosts ComponentHigh177Entries sharp := by
  obtain ⟨a,b,c⟩ := exitsAudit177
  exact ⟨a.fails sharp,b.fails sharp,c.fails sharp⟩

#print axioms exitsAudit177
#print axioms exitsRejects177
end Erdos151.Cap21.Limit.LiveCell
