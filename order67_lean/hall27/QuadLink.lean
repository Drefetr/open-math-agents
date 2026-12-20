import order67_lean.hall27.Quad
import order67_lean.hall27.TenShort

/-! The same two-group incidence constraints in both cases. A disjoint
triple either has a short mask or all its masks have size two. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

theorem quad_repeat (all2 : ∀ {F W Q T w}, Quad.Data F W Q T w → False) : QuadRepeat := by
  intro F A W B x t h d z q tr
  by_cases small : ∃ i, B t i ∧ into F W i ≤ 1
  · exact short_mask_repeat h d z q tr small
  apply Classical.byContradiction
  intro none
  have c := Short.case_of_groups h d z q tr none
  have full (i) (ti : B t i) : into F W i = 2 :=
    Nat.le_antisymm (Short.two c ti) (Nat.le_of_not_lt fun lt => small ⟨i,ti,Nat.le_of_lt_succ lt⟩)
  obtain ⟨w,base,gap,deg⟩ := disjoint_triple_gap c.tf (Nat.le_of_eq z.symm)
    c.singleT c.nt (fun ⟨v,wv,hit⟩ => Nat.not_le_of_gt (Nat.lt_succ_of_le (c.oneW v wv)) hit)
  have hi : into F W w ≤ 3 := c.α (L F W w) (fun _ a => a.1)
    (fun i j a b e => c.tf w i j ⟨a.2,e,F.symm b.2⟩)
  apply all2 (F := F) (W := W) (Q := B x) (T := B t) (w := w)
  refine ⟨c.tf,c.α,z,c.nq,c.nt,base,gap,by omega,c.oneW,full,c.oneQ,c.singleQ,c.singleT,?_⟩
  intro C D U subC subD subU ind noC noD avoid
  apply Nat.le_of_not_lt
  intro big
  obtain ⟨i,j,ci,dj,e⟩ := c.both C D U subC subD subU ind noC noD big
  exact avoid i j ci dj e

end Erdos151.Order67.LocalHall
