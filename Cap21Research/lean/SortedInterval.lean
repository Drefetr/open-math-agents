import SortedProfile177
import FifthInterval

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck.Paired.Live Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open LiveCell Spectrum

variable {b : Layers.Branch} {f : Fork.Support} {h a X Z : ℕ}
    {z : CutRow} {v w t r y : State} {g : ℤ}

theorem appendUnit {D E : ℤ} {L R : Profile} {U V : Entries}
    (p : sortedUnit D L U z v w t r y g) (q : sortedUnit E R V z v w t r y g) :
    sortedUnit (D+E) (L++R) (join L U V) z v w t r y g := by
  refine ⟨StepSix.appendUnit p.1 q.1,p.2.1,⟨?_,?_⟩,?_⟩
  · rw [sum_append,add_mul,p.2.2.1.1,q.2.2.1.1]
  · rw [sum_append,add_mul]
    exact add_lt_add p.2.2.1.2 q.2.2.1.2
  · apply List.all_eq_true.mpr
    intro i hi
    apply ImmediateFee.test_iff.mpr
    intro ell le
    rw [ImmediateFee.bill_add]
    exact add_nonpos (ImmediateFee.test_iff.mp (List.all_eq_true.mp p.2.2.2 i hi) ell le)
      (ImmediateFee.test_iff.mp (List.all_eq_true.mp q.2.2.2 i hi) ell le)

/-- Preserve all six distinguished states, their order and all four counts
    when taking copies and concatenating the endpoint profiles. -/
def Family (z : CutRow) (v w t r y : State) (g : ℤ) (b : Layers.Branch) (f : Fork.Support) (h a Z : ℕ) (D T : ℤ) :=
  ∃ L U, sortedUnit D L U z v w t r y g ∧ (∀ sharp, jointEight b f h a 177 D L U sharp) ∧
    bareMass L U = T ∧ highMass L = D*Z

theorem Family.add {D E T W : ℤ} (p : Family z v w t r y g b f h a Z D T) (q : Family z v w t r y g b f h a Z E W) :
    Family z v w t r y g b f h a Z (D+E) (T+W) := by
  obtain ⟨L,U,left,pl,rfl,cl⟩ := p
  obtain ⟨R,V,right,pr,rfl,cr⟩ := q
  have first := appendUnit left right
  refine ⟨_,_,first,fun sharp => eight_join (pl sharp) (pr sharp) first.1.1.1.1.1.1,crossing_sum L R U V,?_⟩
  rw [add_mul,← cl,← cr]
  exact sum_append L R (fun y => if y.gone then Fork.high y.e else 0)

theorem Fixed.family (p : Fixed b f h a X Z z v w t r y g) :
    ∃ d : ℤ, 0 < d ∧ Family z v w t r y g b f h a Z d (d*X) := by
  obtain ⟨d,L,U,unit,all⟩ := p
  exact ⟨d,(all false).1.1.live.1.1.1.2.1.1,L,U,unit,fun s => (all s).1.1,
    (all false).1.2,(all false).2⟩

theorem common {lo hi : ℕ} (left : Fixed b f h a lo Z z v w t r y g) (right : Fixed b f h a hi Z z v w t r y g) :
    ∃ D : ℤ, 0 < D ∧ ∀ x : ℕ, lo ≤ x → x ≤ hi →
      ∃ L U, sortedUnit D L U z v w t r y g ∧ ∀ sharp, jointZ b f h a x Z 177 D L U sharp := by
  obtain ⟨d,pd,u⟩ := left.family
  obtain ⟨e,pe,u₂⟩ := right.family
  obtain ⟨D,pos,all⟩ := interpolate (Family z v w t r y g b f h a Z) Family.add pd pe u u₂
  refine ⟨D,pos,?_⟩
  intro x lower upper
  obtain ⟨L,U,unit,both,cross,eq⟩ := all x lower upper
  exact ⟨L,U,unit,fun s => ⟨⟨both s,cross⟩,eq⟩⟩

#print axioms appendUnit
#print axioms Family.add
#print axioms common
end Erdos151.Cap21.Limit.Sorted
