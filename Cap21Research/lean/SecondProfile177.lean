import ZProfile177

/-! Two distinct preliminary deletions. Reserve the initial row once, then
    take one whole host and deletion state at the largest remaining score. -/
namespace Erdos151.PriceCheck.Paired.Live.Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial

structure State where
  x : CutRow
  e : ℤ
  B : ℤ

def State.score (v : State) := 3*v.e + 2*v.B

def State.hit (v : State) (x : CutRow) (e B : ℤ) :=
  First.same v.x x ∧ e = v.e ∧ B = v.B

instance (v : State) (x : CutRow) (e B : ℤ) : Decidable (v.hit x e B) := by
  unfold State.hit
  infer_instance

def State.compatible (v : State) (z : CutRow) :=
  v.x.b ≤ v.B + 1 ∧ v.x.b ≤ v.B + z.a ∧ v.score ≤ initial z

instance (v : State) (z : CutRow) : Decidable (v.compatible z) := by
  unfold State.compatible
  infer_instance

end Erdos151.PriceCheck.Paired.Live.Second

namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial

def stepWeight (v : State) (y : Sample) : ℤ :=
  if y.role = Role.pre ∧ v.hit y.x y.e y.B then 1 else 0

def above (v : State) (y : Sample) : ℤ :=
  if y.role = Role.pre ∧ v.score < 3*y.e + 2*y.B then 1 else 0

/-- When the states coincide we need two units. If the first score is
    strictly higher, exactly one unit lies above the second score. -/
def secondUnit (D : ℤ) (L : Profile) (z : CutRow) (v : State) : Prop :=
  firstUnit D L z ∧ v.compatible z ∧
  D + (if v.hit z z.excess z.b then D else 0) ≤ ws L (stepWeight v) ∧
  ws L (above v) = if v.score < initial z then D else 0

instance (D : ℤ) (L : Profile) (z : CutRow) (v : State) :
    Decidable (secondUnit D L z v) := by unfold secondUnit; infer_instance

def jointSecond (b : Layers.Branch) (f : Fork.Support) (h a X Z n : ℕ)
    (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) :=
  jointZ b f h a X Z n D L U sharp ∧ ∃ z v, secondUnit D L z v

end Erdos151.Cap21.Limit.LiveCell

namespace Erdos151.Cap21.Limit.StepTwo
open Erdos151.PriceCheck.Paired.Live Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open LiveCell

def Fixed (b : Layers.Branch) (f : Fork.Support) (h a X Z : ℕ) (z : CutRow) (v : State) : Prop :=
  ∃ D L U, secondUnit D L z v ∧ ∀ sharp, jointZ b f h a X Z 177 D L U sharp

theorem certify {b f} {h a X Z : ℕ} {z v D L U}
    (paid : paidFork b f D L U)
    (unit : secondUnit D L z v)
    (counts : (supportMass L U).1 = D*h ∧ eightMass L U = D*a ∧
      bareMass L U = D*X ∧ highMass L = D*Z) :
    Fixed b f h a X Z z v := by
  obtain ⟨fringe,eight,bare,high⟩ := counts
  exact ⟨D,L,U,unit,fun sharp =>
    ⟨⟨⟨⟨⟨paid.all sharp,(firstTest_iff paid.1.2.1.1).mpr ⟨_,unit.1⟩⟩,fringe⟩,eight⟩,bare⟩,high⟩⟩

#print axioms certify
end Erdos151.Cap21.Limit.StepTwo
