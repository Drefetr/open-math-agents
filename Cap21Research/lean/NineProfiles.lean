import Five177
import NinePrices

/-! Price the degree-nine set and the rowwise minimum on the same
    host profile, with no additional labels. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Nine

def nineOverflow (r : Test) (L : Profile) :=
  ws L fun y => if y.gone then overflow r y.e else 0

def nineBalance (r : Test) (L : Profile) (U : Entries) : ℤ :=
  tally L U (gain r) + ((threshold r:ℤ)+5)*(jointSeven L (tags U)).slack2 + nineOverflow r L

def jointNine (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) : Prop :=
  jointFive n D L U sharp ∧ ∀ b, ∀ i : Fin 19, 0 ≤ nineBalance (b,i) L U

instance (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) :
    Decidable (jointNine n D L U sharp) := by
  unfold jointNine
  infer_instance

/-- At M = 11 report F, B, S, O, P and twice the missed contacts. -/
def nineTotals (L : Profile) (U : Entries) :=
  let r : Test := (false,6)
  (tally L U (lost r), tally L U (boundary r), tally L U (excess r), overflowSum 11 L,
    ws L (fun y => if y.gone then max 0 (y.e-11) else 0), (jointSeven L (tags U)).slack2)

def nineTest (L : Profile) (U : Entries) (lhs one two three : ℤ) : Prop :=
  let (f,b,s,o,p,z) := nineTotals L U
  5*f = lhs ∧ 11*b + 8*z + 5*o + 11*s + 11*p = one ∧
    11*b + 8*z + 5*o + 22*s + 11*p = two ∧
    11*b + 8*z + 5*o + 33*s + 11*p = three ∧
    nineBalance (false,6) L U = 2*(one-lhs) ∧ one ≤ two ∧ two ≤ three ∧ three < lhs

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem nineAudit177 :
    nineTotals Five177Hosts Five177Entries = (128,0,12,5,0,0) ∧
    nineTotals FiveSix177Hosts FiveSix177Entries = (115,7,6,5,0,0) ∧
    nineTest Five177Hosts Five177Entries 640 157 289 421 ∧
    nineTest FiveSix177Hosts FiveSix177Entries 575 168 234 300 := by
  unfold nineTest
  decide +kernel

theorem nineRejects177 (sharp : Bool) :
    ¬ jointNine 177 4 Five177Hosts Five177Entries sharp ∧
    ¬ jointNine 177 4 FiveSix177Hosts FiveSix177Entries sharp := by
  obtain ⟨_,_,a,b⟩ := nineAudit177
  have ha : nineBalance (false,6) Five177Hosts Five177Entries = 2*(157-640) := a.2.2.2.2.1
  have hb : nineBalance (false,6) FiveSix177Hosts FiveSix177Entries = 2*(168-575) := b.2.2.2.2.1
  constructor <;> intro h <;> have := h.2 false 6 <;> omega

#print axioms nineAudit177
#print axioms nineRejects177
end Erdos151.Cap21.Limit.LiveCell
