import order67_lean.hall27.Floors
import order67_lean.hall27.GroupContacts

/-! A position in W can charge repeated hits only to the extent its own
comparison degree falls short of the independence bound. -/

namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

variable {F : Host} {A W : Set67} {B : V → Set67}

/-- Only the indices hit by y are needed to apply the extension test. -/
theorem group_charge (h : GroupData F A W B) (y : V) :
    total (fun x => keep (A x) (max 0 ((into F (B x) y : Int) - 1))) ≤
      13 - (count A : Int) - (into F W y : Int) := by
  let I := fun x => A x ∧ 0 < into F (B x) y
  let N := fun z => W z ∧ F.adj y z
  let R := fun x z => B x z ∧ F.adj y z
  let T := inFibres I R
  let U := fun z => N z ∨ T z
  have adj (z) (uz : U z) : F.adj y z := by
    rcases uz with e|⟨_,_,e⟩
    · exact e.2
    · exact e.2
  have ext := h.extend I U (fun _ i => i.1)
    (by
      rintro z (e|⟨x,i,b⟩)
      · exact .inl e.1
      · exact .inr ⟨x,i,b.1⟩)
    (fun i j a b e => h.triangleFree y i j ⟨adj i a,e,F.symm (adj j b)⟩)
  have size : into F W y + count T ≤ count U :=
    count_disjoint_le (fun _ n => .inl n) (fun _ t => .inr t)
      (by rintro z n ⟨x,i,b⟩; exact h.separate x i.1 z b.1 n.1)
  have cnt : gSum I R = (count T : Int) :=
    sum_fibres I R (fun x z i j v a b => h.unique x z i.1 j.1 v a.1 b.1)
  have exactSum : total (fun x => keep (A x) (max 0 ((into F (B x) y : Int) - 1))) =
      gSum I R - (count I : Int) := by
    unfold gSum
    rw [← indicator,← total_sub]
    apply total_congr
    intro x
    change _ = keep (I x) (into F (B x) y : Int) - keep (I x) 1
    by_cases ax : A x
    · by_cases pos : 0 < into F (B x) y <;> simp [I,keep,ax,pos] <;> omega
    · simp [I,keep,ax]
  rw [exactSum,cnt]
  omega

theorem budget_charge (h : GroupData F A W B)
    (cost : ∀ x, A x → max 1 (count (B x) : Int) ≤
      2 + total (fun y => keep (W y) (max 0 ((into F (B x) y : Int) - 1)))) :
    budget A B ≤ (count A : Int) * 2 + (count W : Int) * (13 - (count A : Int)) -
      twice (cut F W) := by
  let c := fun x y => keep (A x) (keep (W y) (max 0 ((into F (B x) y : Int) - 1)))
  have low : budget A B ≤ (count A : Int) * 2 + total (fun x => total (c x)) := by
    rw [← total_keep,← total_add]
    apply total_le
    intro x
    by_cases ax : A x
    · simp only [c,keep,if_pos ax]
      exact cost x ax
    · simp [c,keep,ax]
  have up : total (fun x => total (c x)) ≤ (count W : Int) * (13 - (count A : Int)) -
      twice (cut F W) := by
    rw [transpose,← sum_degree,← total_keep,← total_sub]
    apply total_le
    intro y
    by_cases wy : W y
    · rw [inside_degree wy]
      simp only [c,keep,if_pos wy]
      exact group_charge h y
    · have off : degree (cut F W) y = 0 := count_empty (fun _ e => wy e.2.1)
      simp [c,keep,wy,off]
  omega

end Erdos151.Order67.LocalHall
