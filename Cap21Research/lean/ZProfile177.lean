import MaxTail

/-! Exact number of deletions of excess at least twelve. The high flag
    tests only presence. Count both the earlier deletions and the last. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live

def highMass (L : Profile) : ℤ :=
  ws L fun y => if y.gone then Fork.high y.e else 0

def jointZ (b : Layers.Branch) (f : Fork.Support) (h a X Z n : ℕ) (D : ℤ) (L : Profile)
    (U : Entries) (sharp : Bool) : Prop :=
  jointBare b f h a X n D L U sharp ∧ highMass L = D*Z

end Erdos151.Cap21.Limit.LiveCell

namespace Erdos151.Cap21.Limit.High
open Erdos151.PriceCheck.Paired.Live
open LiveCell Maximum

def Fixed (b : Layers.Branch) (f : Fork.Support) (h a X Z : ℕ) : Prop :=
  ∃ D L U, firstUnit D L (First.root f) ∧ ∀ sharp, jointZ b f h a X Z 177 D L U sharp

theorem one {p : Point} {h a D L U} (ok : p.tailCheck h a D L U) (eq : highMass L = D) :
    Fixed p.pair p.flags h a p.bound 1 := by
  obtain ⟨paid,unit,fringe,eight,bare⟩ := ok
  exact ⟨D,L,U,unit,fun sharp =>
    ⟨⟨⟨⟨⟨paid.all sharp,(firstTest_iff paid.1.2.1.1).mpr ⟨_,unit⟩⟩,fringe⟩,eight⟩,bare⟩,
      by simpa using eq⟩⟩

#print axioms one
end Erdos151.Cap21.Limit.High
