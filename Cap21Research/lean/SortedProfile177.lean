import ImmediateFee
import SixthBand

/-! Use the same six distinguished copies for all 28 inequalities.
The next height is the maximum of the residual preliminary measure.
It need not carry a whole seventh unit. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand

def history (z : CutRow) (v w t r y : State) : List State :=
  [⟨z,z.excess,z.b⟩,v,w,t,r,y]

def removed (xs : List State) (g : ℤ) : ℤ :=
  ((xs.filter fun x => decide (g ≤ x.score)).length : ℤ)

def nextHeight (D : ℤ) (L : Profile) (xs : List State) (g : ℤ) :=
  ws L (bandWeight (g+1-26)) = D*removed xs (g+1) ∧
    D*removed xs g < ws L (bandWeight (g-26))

def sortedUnit (D : ℤ) (L : Profile) (U : Entries) (z : CutRow) (v w t r y : State) (g : ℤ) :=
  sixthUnit D L z v w t r y ∧ g ≤ y.score ∧ nextHeight D L (history z v w t r y) g ∧
    ImmediateFee.prefixTests D L U (history z v w t r y) g = true

instance (D L U z v w t r y g) : Decidable (sortedUnit D L U z v w t r y g) := by
  unfold sortedUnit nextHeight
  infer_instance

def jointSorted (b : Layers.Branch) (f : Fork.Support) (h a X Z n : ℕ)
    (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) :=
  jointZ b f h a X Z n D L U sharp ∧ ∃ z v w t r y g, sortedUnit D L U z v w t r y g

theorem jointSorted.previous {b f h a X Z n D L U sharp}
    (p : jointSorted b f h a X Z n D L U sharp) : jointSixth b f h a X Z n D L U sharp := by
  obtain ⟨joint,z,v,w,t,r,y,_,unit⟩ := p
  exact ⟨joint,z,v,w,t,r,y,unit.1⟩

#print axioms jointSorted.previous
end Erdos151.Cap21.Limit.LiveCell

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck.Paired.Live Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open LiveCell

def Fixed (b : Layers.Branch) (f : Fork.Support) (h a X Z : ℕ) (z : CutRow) (v w t r y : State)
    (g : ℤ) : Prop :=
  ∃ D L U, sortedUnit D L U z v w t r y g ∧ ∀ sharp, jointZ b f h a X Z 177 D L U sharp

theorem certify {b f} {h a X Z : ℕ} {z v w t r y g D L U}
    (paid : paidFork b f D L U)
    (unit : sortedUnit D L U z v w t r y g)
    (counts : (supportMass L U).1 = D*h ∧ eightMass L U = D*a ∧
      bareMass L U = D*X ∧ highMass L = D*Z) :
    Fixed b f h a X Z z v w t r y g := by
  obtain ⟨fringe,eight,bare,high⟩ := counts
  exact ⟨D,L,U,unit,fun sharp =>
    ⟨⟨⟨⟨⟨paid.all sharp,(firstTest_iff paid.1.2.1.1).mpr ⟨_,unit.1.1.1.1.1.1⟩⟩,fringe⟩,eight⟩,bare⟩,high⟩⟩

#print axioms certify
end Erdos151.Cap21.Limit.Sorted
