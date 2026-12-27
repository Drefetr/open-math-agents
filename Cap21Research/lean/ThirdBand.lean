import ThirdProfile177
import SecondBand

/-! Above the third score at most two units remain. At the score itself
    all three must be present, including repeated copies of a state. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial

variable {D : ℤ} {L : Profile} {z : CutRow} {v w : State} {t : ℤ}

private theorem equal_state {x : State} (h : w.hit x.x x.e x.B) : w = x := by
  obtain ⟨r,a,b⟩ := h
  cases w
  cases x
  simp_all [First.same_iff]

set_option maxHeartbeats 1600000
theorem thirdUnit.lower (u : thirdUnit D L z v w) (high : t ≤ w.score-26) :
    3*D ≤ ws L (bandWeight t) := by
  obtain ⟨⟨first,compat,step,_⟩,⟨ord,_⟩,last,_⟩ := u
  have le := compat.2.2
  let A := w.hit z z.excess z.b
  let B := w.hit v.x v.e v.B
  let C := v.hit z z.excess z.b
  let : Decidable A := inferInstanceAs (Decidable (w.hit z z.excess z.b))
  let : Decidable B := inferInstanceAs (Decidable (w.hit v.x v.e v.B))
  let : Decidable C := inferInstanceAs (Decidable (v.hit z z.excess z.b))
  let left := fun i => if A ∨ C then (0:ℤ) else firstWeight z i
  let middle := fun i => if B then (0:ℤ) else stepWeight v i
  have bound : 3*D ≤ ws L left + ws L middle + ws L (stepWeight w) := by
    have one := first.1
    change D ≤ ws L (fun i => firstWeight z i) at one
    change D + (if C then D else 0) ≤ ws L (fun i => stepWeight v i) at step
    change D*(1+(if A then 1 else 0)+(if B then 1 else 0)) ≤ _ at last
    have eq (b : B) : A ↔ C := by unfold A C; rw [equal_state b]
    have zero : ws L (fun _ => 0) = 0 := by simp [ws]
    by_cases b : B
    · simp only [left,middle,eq b,b,if_true,or_self,zero] at last ⊢
      by_cases c : C <;> simp only [c,if_true,if_false] at last ⊢ <;> omega
    · have disjoint (a : A) (c : C) : False := by
        have e : w = v := (equal_state (x:=⟨z,z.excess,z.b⟩) a).trans (equal_state (x:=⟨z,z.excess,z.b⟩) c).symm
        exact b (by unfold B; rw [e]; exact ⟨First.same_iff.mpr rfl,rfl,rfl⟩)
      by_cases a : A <;> by_cases c : C <;> try exact (disjoint a c).elim
      all_goals
        simp only [left,middle,b,a,c,if_false,if_true,or_true,or_false,zero] at step last ⊢;
        omega
  refine le_trans bound ?_
  rw [← At178.ws_plus,← At178.ws_plus]
  apply Seven.ws_mono
  intro i _
  by_cases l : i.2.role = Role.pre ∧ First.same z i.2.x ∧ i.2.e = z.excess ∧ i.2.B = z.b
  · obtain ⟨p,r,e,b⟩ := l
    have hi : t ≤ 3*i.2.e+2*i.2.B-26 := by rw [e,b]; change t ≤ initial z-26; omega
    rw [bandWeight,if_pos (show i.2.role = Role.pre ∧ t ≤ 3*i.2.e+2*i.2.B-26 from ⟨p,hi⟩)]
    simp only [left,middle,firstWeight,First.matchesRow,stepWeight,p,true_and,if_true,
      ← First.same_iff.mp r,e,b,First.same_iff,and_self]
    change (if A ∨ C then 0 else 1) + (if B then 0 else if C then 1 else 0) +
      (if A then 1 else 0) ≤ (1:ℤ)
    by_cases a : A <;> by_cases c : C <;> by_cases b' : B <;> simp [a,c,b']
    have e : w = v := (equal_state (x:=⟨z,z.excess,z.b⟩) a).trans (equal_state (x:=⟨z,z.excess,z.b⟩) c).symm
    exact (b' (by unfold B; rw [e]; exact ⟨First.same_iff.mpr rfl,rfl,rfl⟩)).elim
  · have z0 : firstWeight z i.2 = 0 := if_neg l
    simp only [left,z0,ite_self,zero_add,middle,stepWeight,bandWeight]
    by_cases m : i.2.role = Role.pre ∧ v.hit i.2.x i.2.e i.2.B
    · obtain ⟨p,r,e,b⟩ := m
      have hi : t ≤ 3*i.2.e+2*i.2.B-26 := by rw [e,b]; change t ≤ v.score-26; omega
      rw [if_pos (show i.2.role = Role.pre ∧ t ≤ 3*i.2.e+2*i.2.B-26 from ⟨p,hi⟩),if_pos (show i.2.role = Role.pre ∧ v.hit i.2.x i.2.e i.2.B from ⟨p,r,e,b⟩),← First.same_iff.mp r,e,b]
      by_cases k : B
      · rw [if_pos k,zero_add]; split <;> decide
      · rw [if_neg k,if_neg (fun h => k h.2)]; decide
    · rw [if_neg m,ite_self,zero_add]
      split
      · rename_i h
        rw [if_pos ⟨h.1,by rw [h.2.2.1,h.2.2.2]; exact high⟩]
      · split <;> decide

theorem thirdUnit.upper (u : thirdUnit D L z v w) (pos : 0 < D) (low : w.score-26 < t) :
    ws L (bandWeight t) ≤ 2*D := by
  refine le_trans (b:=ws L (above w)) (Seven.ws_mono ?_) ?_
  · intro i _
    simp only [bandWeight,above]
    split
    · rename_i h
      rw [if_pos ⟨h.1,by have := h.2; omega⟩]
    · split <;> decide
  rw [u.2.2.2,mul_comm]
  exact mul_le_mul_of_nonneg_right (by unfold Third.higher; split <;> split <;> decide) pos.le

#print axioms thirdUnit.lower
#print axioms thirdUnit.upper
end Erdos151.Cap21.Limit.LiveCell
