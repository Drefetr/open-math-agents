import BareProfiles

/-! Attainment at the reported bound. Each branch uses a single assignment
    for both incidence modes. No upper-bound argument depends on these
    choices of counts or on the preferred first host. -/
namespace Erdos151.Cap21.Limit.Maximum
open Erdos151.PriceCheck.Paired.Live
open LiveCell

structure Point where
  flags : Fork.Support
  pair : Layers.Branch
  bound : ℕ
  deriving DecidableEq

def Point.attained (p : Point) :=
  ∃ h a D L U, firstUnit D L (First.root p.flags) ∧
    ∀ sharp, jointBare p.pair p.flags h a p.bound 177 D L U sharp

def Point.check (p : Point) (h a : ℕ) (D : ℤ) (L : Profile) (U : Entries) :=
  firstChecks p.pair p.flags D L U ∧ (supportMass L U).1 = D*h ∧
    eightMass L U = D*a ∧ bareMass L U = D*p.bound

instance (p : Point) (h a : ℕ) (D : ℤ) (L : Profile) (U : Entries) :
    Decidable (p.check h a D L U) := by unfold Point.check; infer_instance

theorem Point.check.sound {p : Point} {h a D L U} (ok : p.check h a D L U) : p.attained :=
  ⟨h,a,D,L,U,ok.1.2,fun sharp => ⟨⟨⟨ok.1.all sharp,ok.2.1⟩,ok.2.2.1⟩,ok.2.2.2⟩⟩

#print axioms Point.check.sound
end Erdos151.Cap21.Limit.Maximum
