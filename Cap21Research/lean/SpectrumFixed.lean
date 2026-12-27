import MaxTail

/-! Keep the same H, A and first host at both ends of an interval.
    One weighted assignment must work simultaneously in both modes. -/
namespace Erdos151.Cap21.Limit.Maximum
open Erdos151.PriceCheck.Paired.Live
open LiveCell

def Fixed (b : Layers.Branch) (f : Fork.Support) (h a X : ℕ) : Prop :=
  ∃ D L U, firstUnit D L (First.root f) ∧ ∀ sharp, jointBare b f h a X 177 D L U sharp

variable {p : Point} {h a : ℕ} {D : ℤ} {L : Profile} {U : Entries}

theorem Point.check.fixed (ok : p.check h a D L U) : Fixed p.pair p.flags h a p.bound :=
  ⟨D,L,U,ok.1.2,fun sharp => ⟨⟨⟨ok.1.all sharp,ok.2.1⟩,ok.2.2.1⟩,ok.2.2.2⟩⟩

theorem Point.tailCheck.fixed (ok : p.tailCheck h a D L U) : Fixed p.pair p.flags h a p.bound := by
  obtain ⟨paid,unit,fringe,eight,bare⟩ := ok
  exact ⟨D,L,U,unit,fun sharp =>
    ⟨⟨⟨⟨paid.all sharp,(firstTest_iff paid.1.2.1.1).mpr ⟨_,unit⟩⟩,fringe⟩,eight⟩,bare⟩⟩

theorem Point.forget (p : Point) (ok : Fixed p.pair p.flags h a p.bound) : p.attained :=
  ⟨h,a,ok⟩

#print axioms Point.check.fixed
#print axioms Point.tailCheck.fixed
#print axioms Point.forget
end Erdos151.Cap21.Limit.Maximum
