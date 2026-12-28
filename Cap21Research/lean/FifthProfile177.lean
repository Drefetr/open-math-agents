import FourthProfile177

/-! A fifth whole preliminary state. Enumerate the bare edges on the first
    four vertices consistently with all previous bare losses. An earlier
    vertex can lose at most one more bare edge to the fifth vertex. -/
namespace Erdos151.PriceCheck.Paired.Live.Fifth
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial Second

def contacts (z : CutRow) (v w t r : State) (i p q : ℤ) : Prop :=
  let d₂ := (v.x.b:ℤ) - v.B
  let d₃ := (w.x.b:ℤ) - w.B
  let d₄ := (t.x.b:ℤ) - t.B
  let j := d₃ - i
  let k := d₄ - p - q
  let a := (z.a:ℤ) - d₂ - i - p
  let b := (v.x.a:ℤ) - d₂ - j - q
  let c := (w.x.a:ℤ) - d₃ - k
  let d := (t.x.a:ℤ) - d₄
  0 ≤ j ∧ j ≤ 1 ∧ 0 ≤ k ∧ k ≤ 1 ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
    (r.x.b:ℤ) ≤ r.B + min 1 a + min 1 b + min 1 c + min 1 d

def compatible (z : CutRow) (v w t r : State) : Prop :=
  r.score ≤ t.score ∧ ∃ i p q : Fin 2, contacts z v w t r i.val p.val q.val

instance (z : CutRow) (v w t r : State) : Decidable (compatible z v w t r) := by
  unfold compatible contacts
  infer_instance

def copies (z : CutRow) (v w t r : State) : ℤ :=
  Fourth.copies z v w r + (if r.hit t.x t.e t.B then 1 else 0)

def higher (z : CutRow) (v w t r : State) : ℤ :=
  Fourth.higher z v w r + (if r.score < t.score then 1 else 0)

end Erdos151.PriceCheck.Paired.Live.Fifth

namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand

/-- Reserve the first four copies even when states coincide. There may
    be arbitrary ties at the fifth score but no further rows above it. -/
def fifthUnit (D : ℤ) (L : Profile) (z : CutRow) (v w t r : State) : Prop :=
  fourthUnit D L z v w t ∧ Fifth.compatible z v w t r ∧
    D * Fifth.copies z v w t r ≤ ws L (stepWeight r) ∧
    ws L (above r) = D * Fifth.higher z v w t r

instance (D : ℤ) (L : Profile) (z : CutRow) (v w t r : State) :
    Decidable (fifthUnit D L z v w t r) := by unfold fifthUnit; infer_instance

def jointFifth (b : Layers.Branch) (f : Fork.Support) (h a X Z n : ℕ)
    (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) :=
  jointZ b f h a X Z n D L U sharp ∧ ∃ z v w t r, fifthUnit D L z v w t r

theorem jointFifth.previous {b f h a X Z n D L U sharp}
    (p : jointFifth b f h a X Z n D L U sharp) : jointFourth b f h a X Z n D L U sharp := by
  obtain ⟨joint,z,v,w,t,_,unit⟩ := p
  exact ⟨joint,z,v,w,t,unit.1⟩

#print axioms jointFifth.previous
end Erdos151.Cap21.Limit.LiveCell

namespace Erdos151.Cap21.Limit.StepFive
open Erdos151.PriceCheck.Paired.Live Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open LiveCell

def Fixed (b : Layers.Branch) (f : Fork.Support) (h a X Z : ℕ) (z : CutRow) (v w t r : State) : Prop :=
  ∃ D L U, fifthUnit D L z v w t r ∧ ∀ sharp, jointZ b f h a X Z 177 D L U sharp

theorem certify {b f} {h a X Z : ℕ} {z v w t r D L U}
    (paid : paidFork b f D L U)
    (unit : fifthUnit D L z v w t r)
    (counts : (supportMass L U).1 = D*h ∧ eightMass L U = D*a ∧
      bareMass L U = D*X ∧ highMass L = D*Z) :
    Fixed b f h a X Z z v w t r := by
  obtain ⟨fringe,eight,bare,high⟩ := counts
  exact ⟨D,L,U,unit,fun sharp =>
    ⟨⟨⟨⟨⟨paid.all sharp,(firstTest_iff paid.1.2.1.1).mpr ⟨_,unit.1.1.1.1⟩⟩,fringe⟩,eight⟩,bare⟩,high⟩⟩

#print axioms certify
end Erdos151.Cap21.Limit.StepFive
