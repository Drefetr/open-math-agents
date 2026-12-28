import FifthProfile177

/-! Reserve a sixth preliminary state. Enumerate six free binary contacts
    among the first five vertices. Their observed losses determine the
    remaining four contacts. Each residual budget supplies at most one
    further bare edge to vertex six. -/
namespace Erdos151.PriceCheck.Paired.Live.Sixth
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial Second

def contacts (z : CutRow) (v w t r y : State) (i p q a b c : ℤ) : Prop :=
  let u := (v.x.b:ℤ) - v.B
  let j := (w.x.b:ℤ) - w.B - i
  let k := (t.x.b:ℤ) - t.B - p - q
  let d := (r.x.b:ℤ) - r.B - a - b - c
  let A := (z.a:ℤ) - u - i - p - a
  let B := (v.x.a:ℤ) - u - j - q - b
  let C := (w.x.a:ℤ) - i - j - k - c
  let D := (t.x.a:ℤ) - p - q - k - d
  let E := (r.x.a:ℤ) - a - b - c - d
  0 ≤ j ∧ j ≤ 1 ∧ 0 ≤ k ∧ k ≤ 1 ∧ 0 ≤ d ∧ d ≤ 1 ∧
  0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ E ∧
    (y.x.b:ℤ) ≤ y.B + min 1 A + min 1 B + min 1 C + min 1 D + min 1 E

def compatible (z : CutRow) (v w t r y : State) : Prop :=
  y.score ≤ r.score ∧ ∃ i p q a b c : Fin 2,
    contacts z v w t r y i.val p.val q.val a.val b.val c.val

instance (z : CutRow) (v w t r y : State) : Decidable (compatible z v w t r y) := by
  unfold compatible contacts
  infer_instance

def copies (z : CutRow) (v w t r y : State) : ℤ :=
  Fifth.copies z v w t y + (if y.hit r.x r.e r.B then 1 else 0)

def higher (z : CutRow) (v w t r y : State) : ℤ :=
  Fifth.higher z v w t y + (if y.score < r.score then 1 else 0)

end Erdos151.PriceCheck.Paired.Live.Sixth

namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand

/-- Reserve the first five copies even when states coincide. There may
    be arbitrary ties at the sixth score but no further rows above it. -/
def sixthUnit (D : ℤ) (L : Profile) (z : CutRow) (v w t r y : State) : Prop :=
  fifthUnit D L z v w t r ∧ Sixth.compatible z v w t r y ∧
    D * Sixth.copies z v w t r y ≤ ws L (stepWeight y) ∧
    ws L (above y) = D * Sixth.higher z v w t r y

instance (D : ℤ) (L : Profile) (z : CutRow) (v w t r y : State) :
    Decidable (sixthUnit D L z v w t r y) := by unfold sixthUnit; infer_instance

def jointSixth (b : Layers.Branch) (f : Fork.Support) (h a X Z n : ℕ)
    (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) :=
  jointZ b f h a X Z n D L U sharp ∧ ∃ z v w t r y, sixthUnit D L z v w t r y

theorem jointSixth.previous {b f h a X Z n D L U sharp}
    (p : jointSixth b f h a X Z n D L U sharp) : jointFifth b f h a X Z n D L U sharp := by
  obtain ⟨joint,z,v,w,t,r,_,unit⟩ := p
  exact ⟨joint,z,v,w,t,r,unit.1⟩

#print axioms jointSixth.previous
end Erdos151.Cap21.Limit.LiveCell

namespace Erdos151.Cap21.Limit.StepSix
open Erdos151.PriceCheck.Paired.Live Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open LiveCell

def Fixed (b : Layers.Branch) (f : Fork.Support) (h a X Z : ℕ) (z : CutRow) (v w t r y : State) : Prop :=
  ∃ D L U, sixthUnit D L z v w t r y ∧ ∀ sharp, jointZ b f h a X Z 177 D L U sharp

theorem certify {b f} {h a X Z : ℕ} {z v w t r y D L U}
    (paid : paidFork b f D L U)
    (unit : sixthUnit D L z v w t r y)
    (counts : (supportMass L U).1 = D*h ∧ eightMass L U = D*a ∧
      bareMass L U = D*X ∧ highMass L = D*Z) :
    Fixed b f h a X Z z v w t r y := by
  obtain ⟨fringe,eight,bare,high⟩ := counts
  exact ⟨D,L,U,unit,fun sharp =>
    ⟨⟨⟨⟨⟨paid.all sharp,(firstTest_iff paid.1.2.1.1).mpr ⟨_,unit.1.1.1.1.1⟩⟩,fringe⟩,eight⟩,bare⟩,high⟩⟩

#print axioms certify
end Erdos151.Cap21.Limit.StepSix
