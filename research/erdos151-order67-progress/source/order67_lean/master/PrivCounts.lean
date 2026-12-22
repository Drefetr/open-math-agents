import order67_lean.master.PrivValue

/-! The cardinality constraints on the fourteen labelled positions. -/
namespace Erdos151.Order67.Master.Priv
open Reduction Exterior41 Private41
open scoped Classical
namespace Sorted
variable {F : Host} {R N : Set67} {p q : V} {k i j : Nat} {g n : Nat → V}
variable (b : Sorted F R N p q k g n)
include b

theorem rowCount (hi : i < 4) :
    (row i).countP (value F R g n) = if i < k then 3 else 4 := by
  unfold row
  rw [List.countP_map,← b.widths i hi,← b.row_size (b.rows.mem _ hi)]
  apply b.cols.measure b.length (F.adj (n i))
  intro a ha
  exact (contact ha hi).trans ⟨F.symm,F.symm⟩

theorem colCount (hi : i < 10) :
    (column i).countP (value F R g n) = into F N (g i) := by
  unfold column
  rw [List.countP_map]
  apply b.rows.measure b.masks (F.adj (g i))
  exact fun _ ha => contact hi ha

theorem highCount :
    full.countP (value F R g n) ≤ 2 * k := by
  unfold full
  rw [List.countP_map]
  apply Nat.le_trans _ b.high
  exact Nat.le_of_eq (b.cols.measure b.length (fun v => into F R v = 4) (fun _ hi => diag hi))

theorem neighborCount (hi : i < 10) :
    (neighbors i).countP (value F R g n) = into F (core R p q) (g i) := by
  unfold neighbors
  rw [List.countP_map,List.countP_filter]
  apply b.cols.measure b.length (F.adj (g i))
  intro j hj
  by_cases e : i = j
  · subst j
    simp [F.loopless]
  simp [linked hi hj e,Ne.symm e]

theorem degreeCount (hi : i < 10) :
    (flip (atom i i) :: neighbors i).countP (value F R g n) = if i < 6 then 3 else 4 := by
  rw [List.countP_cons,b.neighborCount hi]
  have eq : value F R g n (flip (atom i i)) = true ↔ into F R (g i) ≠ 4 := by
    have neg : value F R g n (flip (atom i i)) = !value F R g n (atom i i) :=
      signed_neg _ _
    rw [neg,Bool.not_eq_true',Bool.eq_false_iff]
    unfold Ne
    rw [diag hi]
  have d := b.pop (g i)
  rw [b.west hi,b.east hi] at d
  have := degree4 b.tf b.alpha (b.cols.mem i hi).1
  have := b.baseSize
  simp only [eq]
  unfold side at d
  by_cases l : i < 6
  · rw [if_pos l]
    by_cases z : i < 3
    · simp [z] at d
      split <;> omega
    · simp [z,l] at d
      split <;> omega
  · rw [if_neg l]
    simp [l,show ¬i < 3 by omega] at d
    split <;> omega

theorem counts (t : Nat) (ht : t ≤ 24) :
    (bounds k t).1 ≤ (pool t).countP (value F R g n) ∧
    (pool t).countP (value F R g n) ≤ (bounds k t).2 := by
  unfold pool bounds
  by_cases h : t < 4
  · rw [if_pos h,if_pos h,b.rowCount h]
    split <;> decide
  rw [if_neg h,if_neg h]
  by_cases hc : t < 14
  · have a : t - 4 < 10 := by omega
    rw [if_pos hc,if_pos hc,b.colCount a]
    exact b.multiplicity (b.cols.mem _ a)
  rw [if_neg hc,if_neg hc]
  by_cases hd : t < 24
  · have a : t - 14 < 10 := by omega
    rw [if_pos hd,if_pos hd,b.degreeCount a]
    by_cases l : t < 20
    · rw [if_pos l,if_pos (show t-14 < 6 by omega)]
      decide
    · rw [if_neg l,if_neg (show ¬ t-14 < 6 by omega)]
      decide
  rw [if_neg hd,if_neg hd]
  exact ⟨Nat.zero_le _,b.highCount⟩
end Sorted
end Erdos151.Order67.Master.Priv
