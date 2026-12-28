import ThirdProfile177

/-! A whole fourth deletion at the largest remaining score. Track which
    of the first two vertices paid for the third vertex's bare losses.
    Each earlier vertex has at most one bare edge to the fourth. -/
namespace Erdos151.PriceCheck.Paired.Live.Fourth
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial Second

def contact (z : CutRow) (v w t : State) (i : ℤ) : Prop :=
  let used := (v.x.b:ℤ) - v.B
  let prior := (w.x.b:ℤ) - w.B
  let j := prior - i
  0 ≤ j ∧ j ≤ 1 ∧ used + i ≤ z.a ∧ used + j ≤ v.x.a ∧ prior ≤ w.x.a ∧
    (t.x.b:ℤ) ≤ t.B + min 1 ((z.a:ℤ)-used-i) +
      min 1 ((v.x.a:ℤ)-used-j) + min 1 ((w.x.a:ℤ)-prior)

def compatible (z : CutRow) (v w t : State) : Prop :=
  t.score ≤ w.score ∧ (contact z v w t 0 ∨ contact z v w t 1)

instance (z : CutRow) (v w t : State) : Decidable (compatible z v w t) := by
  unfold compatible contact
  infer_instance

def copies (z : CutRow) (v w t : State) : ℤ :=
  Third.copies z v t + (if t.hit w.x w.e w.B then 1 else 0)

def higher (z : CutRow) (v w t : State) : ℤ :=
  Third.higher z v t + (if t.score < w.score then 1 else 0)

end Erdos151.PriceCheck.Paired.Live.Fourth

namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand

/-- Reserve the first three copies even when states coincide. There may
    be arbitrary ties at the fourth score but no further rows above it. -/
def fourthUnit (D : ℤ) (L : Profile) (z : CutRow) (v w t : State) : Prop :=
  thirdUnit D L z v w ∧ Fourth.compatible z v w t ∧
    D * Fourth.copies z v w t ≤ ws L (stepWeight t) ∧
    ws L (above t) = D * Fourth.higher z v w t

instance (D : ℤ) (L : Profile) (z : CutRow) (v w t : State) :
    Decidable (fourthUnit D L z v w t) := by unfold fourthUnit; infer_instance

def jointFourth (b : Layers.Branch) (f : Fork.Support) (h a X Z n : ℕ)
    (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) :=
  jointZ b f h a X Z n D L U sharp ∧ ∃ z v w t, fourthUnit D L z v w t

theorem jointFourth.previous {b f h a X Z n D L U sharp}
    (p : jointFourth b f h a X Z n D L U sharp) : jointThird b f h a X Z n D L U sharp := by
  obtain ⟨joint,z,v,w,_,unit⟩ := p
  exact ⟨joint,z,v,w,unit.1⟩

#print axioms jointFourth.previous
end Erdos151.Cap21.Limit.LiveCell

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck.Paired.Live Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open LiveCell

def Fixed (b : Layers.Branch) (f : Fork.Support) (h a X Z : ℕ) (z : CutRow) (v w t : State) : Prop :=
  ∃ D L U, fourthUnit D L z v w t ∧ ∀ sharp, jointZ b f h a X Z 177 D L U sharp

theorem certify {b f} {h a X Z : ℕ} {z v w t D L U}
    (paid : paidFork b f D L U)
    (unit : fourthUnit D L z v w t)
    (counts : (supportMass L U).1 = D*h ∧ eightMass L U = D*a ∧
      bareMass L U = D*X ∧ highMass L = D*Z) :
    Fixed b f h a X Z z v w t := by
  obtain ⟨fringe,eight,bare,high⟩ := counts
  exact ⟨D,L,U,unit,fun sharp =>
    ⟨⟨⟨⟨⟨paid.all sharp,(firstTest_iff paid.1.2.1.1).mpr ⟨_,unit.1.1.1⟩⟩,fringe⟩,eight⟩,bare⟩,high⟩⟩

#print axioms certify
end Erdos151.Cap21.Limit.StepFour
