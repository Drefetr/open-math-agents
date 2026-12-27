import SevenLinear178

/-! Charge the two terminal degrees to their original host. A tag
    contributes in proportion to its count, even if its host was split. -/
namespace Erdos151.Cap21.Limit.Seven
open Role Finset Erdos151.Adaptive.Trial
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open At178 (adj ws_append)

def line (d : ℕ) : ℤ := min (-2170) (-1774 - 36*(d:ℤ))

/-- The terminal comparison lies below both affine functions on every
    valid degree. The linear bounds themselves are defined on all naturals. -/
theorem lines (d : ℕ) (h : d ≤ 21) : adj 154 d ≤ line d ∧ adj 114 d ≤ -1710 := by
  have tab : (List.range 22).all (fun i => decide (
      adj 154 i ≤ line i ∧ adj 114 i ≤ -1710)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp tab d (List.mem_range.mpr (by omega)))

theorem pair (x : CutRow) (on : x.live = true) (a : Tag) :
    -correction x + (100 * line a.left + 100 * line a.right) ≤
      3600 * bareGap x ((a.left : ℤ) + a.right) := by
  simp only [line,correction,bareGap,CutRow.width,CutRow.d,CutRow.excess,CutRow.r,on,if_true]
  omega

def debit (y : Sample) : ℤ :=
  if y.role = stay then -correction y.x else if y.role = d1 then 100 * line y.d else 0

def charge (cost : CutRow → ℤ) (rows : List (ℕ × CutRow)) (i : ℕ) : ℤ :=
  (rows[i]?.map fun p => -cost p.2).getD 0

theorem split_rows (cost : CutRow → ℤ) {rows : List (ℕ × CutRow)} {tags : List Tag}
    (ok : attached rows tags) :
    (rows.map fun p => (p.1:ℤ) * -cost p.2).sum =
      (tags.map fun a => (a.count:ℤ) * charge cost rows a.index).sum := by
  have counts := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1
  let rowSum (ts : List Tag) (j : ℕ) :=
    (((ts.filter fun a => a.index == j).map Tag.count).sum:ℤ) * charge cost rows j
  have eq (ts : List Tag) : ∑ j ∈ range rows.length, rowSum ts j =
      (ts.map fun a => (a.count:ℤ) * charge cost rows a.index).sum := by
    induction ts with
    | nil => simp [rowSum]
    | cons a ts ih =>
      have step (j) : rowSum (a::ts) j =
          (if a.index = j then (a.count:ℤ) * charge cost rows j else 0) + rowSum ts j := by
        by_cases h : a.index = j <;> simp [rowSum,h,add_mul]
      simp only [step,sum_add_distrib,sum_ite_eq,ih,List.map_cons,List.sum_cons,mem_range]
      split
      · rfl
      · rename_i h
        simp [charge,List.getElem?_eq_none (Nat.le_of_not_lt h)]
  rw [← eq]
  have ofn := List.map_ofFn (f := rows.get) (g := fun p => (p.1:ℤ) * -cost p.2)
  rw [List.ofFn_get] at ofn
  rw [ofn,List.sum_ofFn,sum_range]
  refine sum_congr rfl fun j _ => ?_
  have c := of_decide_eq_true (counts j (List.mem_range.mpr j.isLt))
  unfold rowSum
  rw [c]
  simp [charge,j.isLt]

private theorem account (L : Profile) (tags : List Tag) :
    ws (withTags L tags) debit =
      ((stayRows L).map fun p => (p.1:ℤ) * -correction p.2).sum +
      (tags.map fun a => (a.count:ℤ) * (100 * line a.left + 100 * line a.right)).sum := by
  have host : ws (L.filter fun a => decide a.2.graph) debit =
      ((stayRows L).map fun p => (p.1:ℤ) * -correction p.2).sum := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      obtain ⟨c,⟨r,x,e,B,d⟩⟩ := a
      cases r <;> simp [stayRows,Sample.graph,ws,debit] at ih ⊢ <;> exact ih
  rw [withTags,ws_append,ws_append,host]
  simp [terminalSide,Function.comp_def,ws,debit,Tag.degree,mul_add,List.sum_map_add,add_assoc]

theorem attached_debit {L : Profile} {tags : List Tag} (ok : attached (stayRows L) tags) :
    ws (withTags L tags) debit ≤ 3600*(jointSeven L tags).bare := by
  rw [account,split_rows correction ok,← List.sum_map_add]
  change _ ≤ 3600 * (tags.map (tagCost (stayRows L) bareGap)).sum
  rw [← List.sum_map_mul_left]
  refine List.sum_le_sum fun a ha => ?_
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 a ha
  cases e : (stayRows L)[a.index]? with
  | none => rw [e] at h; contradiction
  | some p =>
    obtain ⟨n,x⟩ := p
    rw [e] at h
    have v := of_decide_eq_true h
    have b := mul_le_mul_of_nonneg_left (pair x v.2.1 a) (Int.natCast_nonneg a.count)
    simp only [charge,e,Option.map_some,Option.getD_some,tagCost]
    linarith only [b]

#print axioms lines
#print axioms pair
#print axioms attached_debit
end Erdos151.Cap21.Limit.Seven
