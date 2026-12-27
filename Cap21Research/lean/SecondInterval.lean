import SecondProfile177
import ZInterval177

namespace Erdos151.Cap21.Limit.StepTwo
open Erdos151.PriceCheck.Paired.Live Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open LiveCell Spectrum

variable {b : Layers.Branch} {f : Fork.Support} {h a X Z : ℕ}
    {z : CutRow} {v : State}

theorem appendUnit {D E : ℤ} {L R : Profile} (p : secondUnit D L z v)
    (q : secondUnit E R z v) : secondUnit (D+E) (L++R) z v := by
  refine ⟨first_append p.1 q.1,p.2.1,?_,?_⟩
  · have lp := p.2.2.1
    have lq := q.2.2.1
    rw [sum_append]
    split <;> rename_i test <;> simp only [test,if_true,if_false] at lp lq <;> omega
  · rw [sum_append,p.2.2.2,q.2.2.2]
    split <;> simp

/-- Preserve both distinguished states, their order and all four counts
    when taking copies and concatenating the endpoint profiles. -/
def Family (z : CutRow) (v : State) (b : Layers.Branch) (f : Fork.Support) (h a Z : ℕ) (D T : ℤ) :=
  ∃ L U, secondUnit D L z v ∧ (∀ sharp, jointEight b f h a 177 D L U sharp) ∧
    bareMass L U = T ∧ highMass L = D*Z

theorem Family.add {D E T W : ℤ} (p : Family z v b f h a Z D T) (q : Family z v b f h a Z E W) :
    Family z v b f h a Z (D+E) (T+W) := by
  obtain ⟨L,U,left,pl,rfl,cl⟩ := p
  obtain ⟨R,V,right,pr,rfl,cr⟩ := q
  have first := appendUnit left right
  refine ⟨_,_,first,fun sharp => eight_join (pl sharp) (pr sharp) first.1,crossing_sum L R U V,?_⟩
  rw [add_mul,← cl,← cr]
  exact sum_append L R (fun y => if y.gone then Fork.high y.e else 0)

theorem Fixed.family (p : Fixed b f h a X Z z v) :
    ∃ d : ℤ, 0 < d ∧ Family z v b f h a Z d (d*X) := by
  obtain ⟨d,L,U,unit,all⟩ := p
  exact ⟨d,(all false).1.1.live.1.1.1.2.1.1,L,U,unit,fun s => (all s).1.1,
    (all false).1.2,(all false).2⟩

theorem common {lo hi : ℕ} (left : Fixed b f h a lo Z z v) (right : Fixed b f h a hi Z z v) :
    ∃ D : ℤ, 0 < D ∧ ∀ x : ℕ, lo ≤ x → x ≤ hi →
      ∃ L U, secondUnit D L z v ∧ ∀ sharp, jointZ b f h a x Z 177 D L U sharp := by
  obtain ⟨d,pd,u⟩ := left.family
  obtain ⟨e,pe,w⟩ := right.family
  obtain ⟨D,pos,all⟩ := interpolate (Family z v b f h a Z) Family.add pd pe u w
  refine ⟨D,pos,?_⟩
  intro x lower upper
  obtain ⟨L,U,unit,both,cross,eq⟩ := all x lower upper
  exact ⟨L,U,unit,fun s => ⟨⟨both s,cross⟩,eq⟩⟩

#print axioms appendUnit
#print axioms Family.add
#print axioms common
end Erdos151.Cap21.Limit.StepTwo
