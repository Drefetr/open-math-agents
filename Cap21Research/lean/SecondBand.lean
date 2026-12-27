import SecondProfile177
import MaxScreen

/-! For every threshold, a second deletion rules out preliminary mass
    strictly between one and two units at or above that threshold. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial

def bandWeight (t : ℤ) (y : Sample) : ℤ :=
  if y.role = Role.pre ∧ t ≤ 3*y.e+2*y.B-26 then 1 else 0

def side (L : Profile) (D t : ℤ) (large : Bool) : Prop :=
  if large then 2*D ≤ ws L (bandWeight t) else ws L (bandWeight t) ≤ D

variable {D : ℤ} {L : Profile} {z : CutRow} {v : State}

theorem firstUnit.le {x : CutRow} (pos : 0 < D) (a : firstUnit D L x)
    (b : firstUnit D L z) : initial x ≤ initial z := by
  obtain ⟨u,hu,pre,rfl,_⟩ := first_present pos a
  exact of_decide_eq_true (List.all_eq_true.mp b.2 u hu) (Or.inr (Or.inl pre))

theorem secondUnit.split (unit : secondUnit D L z v) (pos : 0 < D) (t : ℤ) :
    ∃ large, side L D t large := by
  obtain ⟨first,compat,step,eq⟩ := unit
  by_cases high : t ≤ v.score-26
  · refine ⟨true,?_⟩
    change 2*D ≤ ws L (bandWeight t)
    have cap := compat.2.2
    by_cases same : v.hit z z.excess z.b
    · rw [if_pos same,← two_mul] at step
      refine le_trans step (Seven.ws_mono ?_)
      intro i _
      simp only [stepWeight,bandWeight]
      split
      · rename_i h
        rw [if_pos ⟨h.1,by rw [h.2.2.1,h.2.2.2]; exact high⟩]
      · split <;> decide
    · rw [if_neg same,add_zero] at step
      rw [two_mul]
      refine le_trans (add_le_add first.1 step) ?_
      rw [firstMass,← At178.ws_plus]
      apply Seven.ws_mono
      intro i _
      simp only [firstWeight,stepWeight,bandWeight]
      split
      · rename_i h
        obtain ⟨pre,r,e,b⟩ := h
        rw [← First.same_iff.mp r,e,b,if_neg (fun h => same h.2),
          if_pos ⟨pre,by change t ≤ initial z - 26; omega⟩,add_zero]
      · rw [zero_add]
        split
        · rename_i h
          rw [if_pos ⟨h.1,by rw [h.2.2.1,h.2.2.2]; exact high⟩]
        · split <;> decide
  · refine ⟨false,?_⟩
    change ws L (bandWeight t) ≤ D
    refine le_trans (b:=ws L (above v)) (Seven.ws_mono ?_) (by rw [eq]; split <;> omega)
    intro i _
    simp only [bandWeight,above]
    split
    · rename_i h
      rw [if_pos ⟨h.1,by have := h.2; omega⟩]
    · split <;> decide

#print axioms firstUnit.le
#print axioms secondUnit.split
end Erdos151.Cap21.Limit.LiveCell
