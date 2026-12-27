import SecondProfile177

/-! Reserve a third whole host and deletion state. Each of the two
    previously chosen vertices can account for at most one bare loss.
    Subtract their mutual bare edge from both budgets first. -/
namespace Erdos151.PriceCheck.Paired.Live.Third
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial Second

def compatible (z : CutRow) (v w : State) : Prop :=
  let used := (v.x.b:ℤ) - v.B
  w.score ≤ v.score ∧
    (w.x.b:ℤ) ≤ w.B + min 1 ((z.a:ℤ)-used) + min 1 ((v.x.a:ℤ)-used)

instance (z : CutRow) (v w : State) : Decidable (compatible z v w) := by
  unfold compatible
  infer_instance

def copies (z : CutRow) (v w : State) : ℤ :=
  1 + (if w.hit z z.excess z.b then 1 else 0) + (if w.hit v.x v.e v.B then 1 else 0)

def higher (z : CutRow) (v w : State) : ℤ :=
  (if w.score < initial z then 1 else 0) + (if w.score < v.score then 1 else 0)

end Erdos151.PriceCheck.Paired.Live.Third

namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand

/-- Reserve the first two copies even when states coincide. There may
    be arbitrary ties at the third score but no further rows above it. -/
def thirdUnit (D : ℤ) (L : Profile) (z : CutRow) (v w : State) : Prop :=
  secondUnit D L z v ∧ Third.compatible z v w ∧
    D * Third.copies z v w ≤ ws L (stepWeight w) ∧
    ws L (above w) = D * Third.higher z v w

instance (D : ℤ) (L : Profile) (z : CutRow) (v w : State) :
    Decidable (thirdUnit D L z v w) := by unfold thirdUnit; infer_instance

def jointThird (b : Layers.Branch) (f : Fork.Support) (h a X Z n : ℕ)
    (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) :=
  jointZ b f h a X Z n D L U sharp ∧ ∃ z v w, thirdUnit D L z v w

theorem jointThird.previous {b f h a X Z n D L U sharp}
    (p : jointThird b f h a X Z n D L U sharp) : jointSecond b f h a X Z n D L U sharp := by
  obtain ⟨joint,z,v,_,unit⟩ := p
  exact ⟨joint,z,v,unit.1⟩

#print axioms jointThird.previous
end Erdos151.Cap21.Limit.LiveCell

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck.Paired.Live Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open LiveCell

def Fixed (b : Layers.Branch) (f : Fork.Support) (h a X Z : ℕ) (z : CutRow) (v w : State) : Prop :=
  ∃ D L U, thirdUnit D L z v w ∧ ∀ sharp, jointZ b f h a X Z 177 D L U sharp

theorem certify {b f} {h a X Z : ℕ} {z v w D L U}
    (paid : paidFork b f D L U)
    (unit : thirdUnit D L z v w)
    (counts : (supportMass L U).1 = D*h ∧ eightMass L U = D*a ∧
      bareMass L U = D*X ∧ highMass L = D*Z) :
    Fixed b f h a X Z z v w := by
  obtain ⟨fringe,eight,bare,high⟩ := counts
  exact ⟨D,L,U,unit,fun sharp =>
    ⟨⟨⟨⟨⟨paid.all sharp,(firstTest_iff paid.1.2.1.1).mpr ⟨_,unit.1.1⟩⟩,fringe⟩,eight⟩,bare⟩,high⟩⟩

#print axioms certify
end Erdos151.Cap21.Limit.StepThree
