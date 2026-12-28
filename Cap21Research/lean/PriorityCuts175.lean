import PriorityFit175
import PriorityEnergy175

/-!
Every slice uses the initial rows and the same selected vertex labels.
Above the terminal maximum its high rows are exactly the initial segment
of deletions. The remaining chosen rows carry the suffix excess price.
-/
namespace Erdos151.Cap21.Priority
open Erdos151.Cap19 (Slice Bounds)
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Reach (large remnant links supply drop cost gap width off Direction budget twenty)
open scoped Classical
noncomputable section
variable {n : ℕ}

variable {G : SimpleGraph (Fin n)} {T : Finset (Fin n)}
  {z : Fin n} {D : Fin n → Finset (Fin n)} {k : ℕ} {m p : ℤ}

private theorem score_eq179 (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) :
    -priorityScore 21 G P x = 2*extraAt G P x + into (bare G) P x := by
  unfold priorityScore
  omega

private theorem sum_value (j : Slice) (m : ℤ) (S : Finset (Fin n))
    (c t e : Fin n → ℤ) :
    (∑ y ∈ S, j.value m (c y) (t y) (e y)) =
      j.value m (∑ y ∈ S, c y) (∑ y ∈ S, t y) (∑ y ∈ S, e y) := by
  by_cases hit : m < j.r
  · simp only [Erdos151.Cap19.Slice.value,if_pos hit,sum_add_distrib,sum_sub_distrib,← mul_sum]
  · simp only [Erdos151.Cap19.Slice.value,if_neg hit,sum_const_zero]

private theorem add_value (j : Slice) (m c t e a b : ℤ) :
    j.value m c t e + j.value m a b 0 = j.value m (c+a) (t+b) e := by
  unfold Erdos151.Cap19.Slice.value
  split <;> ring

/-- Split the host sum exactly at the selected prefix. The terminal vertex
is in T, hence it contributes no suffix excess. -/
private theorem sum_slice (sub : univ \ T ⊆ liveSet G univ) (j : Slice) (m : ℤ)
    (z : Fin n) (D : Fin n → Finset (Fin n)) :
    (∑ y ∈ liveSet G univ, slice j m (cutRow G y) (decide (y ∉ T)) (large G D y)
      (extraAt G (D y) y) (remnant G T z D y)) =
    let A := frontSet 21 G T D j.r
    let late := ∑ x ∈ (univ \ T) \ A, drop (large G D x) (extraAt G (D x) x)
    let c := (∑ y ∈ liveSet G univ \ A, max 0 (min (extraAt G univ y) ((j.r-1-remnant G T z D y)/2))) + 8*(A.card:ℤ)
    let t := (∑ y ∈ liveSet G univ \ A, (max 0 (min (extraAt G univ y) ((j.r-1-into (bare G) univ y)/2)))) +
      (∑ x ∈ A, into (bare G) (liveSet G univ) x) + 8*(A.card:ℤ)
    j.value m c t late := by
  let A := frontSet 21 G T D j.r
  let S := liveSet G univ
  let cost := fun y => slice j m (cutRow G y) (decide (y ∉ T)) (large G D y)
    (extraAt G (D y) y) (remnant G T z D y)
  have inc : A ⊆ S := (filter_subset ..).trans sub
  have test (y : Fin n) : y ∈ A ↔
      y ∉ T ∧ j.r ≤ 2*extraAt G (D y) y + into (bare G) (D y) y := by
    simp only [A,frontSet,mem_filter,mem_sdiff,mem_univ,true_and,levelAt,score_eq179]
  have start : (∑ y ∈ A, cost y) =
      j.value m (8*(A.card:ℤ)) ((∑ y ∈ A, into (bare G) S y) + 8*(A.card:ℤ)) 0 := by
    have eq : (∑ y ∈ A, cost y) =
        ∑ y ∈ A, j.value m 8 (8+into (bare G) S y) 0 := by
      apply sum_congr rfl
      intro y hy
      have rem : remnant G T z D y = into (bare G) (D y) y := by
        unfold remnant
        rw [if_neg (fun h => ((test y).mp hy).1 (mem_erase.mp h).2)]
      simp only [rem,cost,slice,Bool.and_eq_true,decide_eq_true_eq,if_pos ((test y).mp hy),
        row_a179,S]
    rw [eq,sum_value j m A (fun _ => 8) (fun y => 8+into (bare G) S y) (fun _ => 0)]
    rw [sum_add_distrib,sum_const,sum_const_zero,nsmul_eq_mul,mul_comm (A.card:ℤ),add_comm]
  have rest : (∑ y ∈ S \ A, cost y) =
      j.value m (∑ y ∈ S \ A, max 0 (min (extraAt G univ y) ((j.r-1-remnant G T z D y)/2)))
        (∑ y ∈ S \ A, (max 0 (min (extraAt G univ y) ((j.r-1-into (bare G) univ y)/2))))
        (∑ y ∈ (univ \ T) \ A, drop (large G D y) (extraAt G (D y) y)) := by
    let c := fun y => max 0 (min (extraAt G univ y) ((j.r-1-remnant G T z D y)/2))
    let t := fun y => max 0 (min (extraAt G univ y) ((j.r-1-into (bare G) univ y)/2))
    let e := fun y => if y ∉ T then drop (large G D y) (extraAt G (D y) y) else 0
    have eq : (∑ y ∈ S \ A, cost y) = ∑ y ∈ S \ A, j.value m (c y) (t y) (e y) := by
      apply sum_congr rfl
      intro y hy
      obtain ⟨live,out⟩ := mem_sdiff.mp hy
      have skip := mt (test y).mpr out
      have skip' : ¬(y ∉ T ∧ j.r ≤ 2*extraAt G (D y) y + remnant G T z D y) := by
        rintro ⟨a,b⟩
        unfold remnant at b
        rw [if_neg (fun h => a (mem_erase.mp h).2)] at b
        exact skip ⟨a,b⟩
      simp only [cost,slice,Bool.and_eq_true,decide_eq_true_eq,if_neg skip',c,t,e,
        row_excess179 live,row_b179]
    have mask : (S \ A).filter (fun y => y ∉ T) = (univ \ T) \ A := by
      ext y
      constructor
      · intro h
        obtain ⟨hy,miss⟩ := mem_filter.mp h
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,miss⟩,(mem_sdiff.mp hy).2⟩
      · intro h
        obtain ⟨hy,miss⟩ := mem_sdiff.mp h
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨sub hy,miss⟩,(mem_sdiff.mp hy).2⟩
    rw [eq,sum_value j m (S \ A) c t e]
    unfold e
    rw [← sum_filter,mask]
  rw [← sum_sdiff (f := cost) inc,rest,start,add_value,← add_assoc _ _ (8*(A.card:ℤ))]

private theorem slice_bound (s : Run 21 20 16 G T z D univ k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) (sub : univ \ T ⊆ liveSet G univ)
    (low : ∀ y ∈ liveSet G T, -m ≤ priorityScore 21 G T y) (j : Slice) :
    j.value m (base179 k) (base179 k) 0 ≤
      ∑ y ∈ liveSet G univ, slice j m (cutRow G y) (decide (y ∉ T)) (large G D y)
        (extraAt G (D y) y) (remnant G T z D y) := by
  rw [sum_slice sub j m z D]
  dsimp only
  by_cases hit : m < j.r
  · have strict (y) (hy : y ∈ liveSet G T) : -j.r < priorityScore 21 G T y :=
      lt_of_lt_of_le (by omega) (low y hy)
    obtain ⟨c,t,cs,ts⟩ := threshold s h4 cap (by decide)
      (fun _ w => (intrinsic20 h4 w).1) (fun _ w => (intrinsic20 h4 w).2) sub strict
    simp only [Erdos151.Cap19.Slice.value,if_pos hit]
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left c (Int.natCast_nonneg j.c))
      (mul_le_mul_of_nonneg_left t (Int.natCast_nonneg j.t)))
      (mul_le_mul_of_nonneg_left cs (Int.natCast_nonneg j.cs)))
      (mul_le_mul_of_nonneg_left ts (Int.natCast_nonneg j.ts))
  · simp only [Erdos151.Cap19.Slice.value,if_neg hit,le_refl]

/-- Any finite collection of these thresholds can be priced simultaneously.
All selected degrees and the terminal maximum refer to one series. -/
theorem cuts_bound (s : Run 21 20 16 G T z D univ k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) (sub : univ \ T ⊆ liveSet G univ)
    (low : ∀ y ∈ liveSet G T, -m ≤ priorityScore 21 G T y) (js : List Slice) :
    (js.map fun j => j.value m (base179 k) (base179 k) 0).sum ≤
      ∑ y ∈ liveSet G univ, (js.map fun j => slice j m (cutRow G y) (decide (y ∉ T)) (large G D y)
        (extraAt G (D y) y) (remnant G T z D y)).sum := by
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib]
    exact add_le_add (slice_bound s h4 cap sub low j) ih

#print axioms cuts_bound
end
end Erdos151.Cap21.Priority
