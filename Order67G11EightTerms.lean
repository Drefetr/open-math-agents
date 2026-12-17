import Order67G11SevenScan
import Order67G11EightPairs

/-! The excess calculation includes a charge of fifteen for every
live vertex of type (13,5,3). The pointwise comparison uses this
charge explicitly in place of the previous no-hit condition. -/
namespace Erdos151.Order67.G11.Eight
open Frontier.Transfer

def reqSmall8 : TwentyFive.Requirement := ⟨240,0,606,324,405,921138,0,0,false⟩

def levy (small f : Bool) (d b t : Nat) :=
  if small then Seven.levy d b + (if f ∧ d = 13 ∧ b = 5 ∧ t = 3 then 15 else 0) else 0

def clear (T : TwentyFive.Offer) : TwentyFive.Offer := {T with miss := 0}

def clip (a c d b t : Nat) :=
  if d = b ∧ b = 11 ∧ t ≤ 6 then 10 else Seven.clip a c d b t

structure Schedule where
  small : Bool
  cut126 : Nat
  cut128 : Nat
  use130 : Bool
  lam4 : Nat
  lam5 : Nat

def Schedule.bonus (P : Schedule) (L : Band.System) (f : Bool) (d b t : Nat) :=
  if P.use130 then top f (Pure.idx f d b) b t (Pure.entry L f d b t) P.lam4 P.lam5 else 0

abbrev Tax := Bool → Nat → Nat → Nat → Nat

/-- Prices which are checked locally and later balanced on the
actual links. A signed change of price is valid when its sum is nonnegative. -/
structure Plan where
  boost : Nat → Nat → Nat → Nat
  bonus : Band.System → Nat → Bool → Nat → Nat → Nat → Nat
  tax : Tax
  pairs : Band.System → Pure.Rebate → Nat → Bool
  off : Prop
  transfer : Bool → Nat → Nat → Nat → Int

def plan (P : Schedule) : Plan :=
  ⟨clip P.cut126 P.cut128, fun L _ => P.bonus L, levy P.small,
    fun L R rho => checkPairs L R rho P.lam4 P.lam5,
    P.use130 = false → P.lam4 = 0 ∧ P.lam5 = 0, fun _ _ _ _ => 0⟩

def adjust (K : Nat) (T : TwentyFive.Offer) (rho zRate : Nat) (P : Plan)
    (f : Bool) (d b t : Nat) : Int :=
  let p := Pure.entry T.base.L f d b t
  Triple.adjust K T.base.L T.rebate rho f d b t -
    (Extended.rawPlus d b t : Int) * ((p.q.raw : Int) - Band.heavyFee T.base.L b) -
    Int.ofNat (p.q.clipped * P.boost d b t) -
    Int.ofNat (P.bonus T.base.L rho f d b t) + Int.ofNat (zRate * Extended.deficit d b t) -
    Int.ofNat (T.scale * P.tax f d b t) + P.transfer f d b t

abbrev population := Seven.population

end Erdos151.Order67.G11.Eight
