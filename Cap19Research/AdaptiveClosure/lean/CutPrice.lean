import Suffix147
import HostPrice

/-!
Every slice uses the initial rows and the same selected vertex labels.
Above the terminal maximum its high rows are exactly the initial segment
of deletions. The remaining chosen rows carry the suffix excess price.
-/
namespace Erdos151.Cap19
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {G : SimpleGraph (Fin 147)} {T : Finset (Fin 147)}
  {z : Fin 147} {D : Fin 147 → Finset (Fin 147)} {k : ℕ} {m p : ℤ}

private theorem score_eq147 (G : SimpleGraph (Fin 147)) (P : Finset (Fin 147)) (x : Fin 147) :
    -adaptiveScore 19 G P x = 3*extraAt G P x + 2*into (bare G) P x - 22 := by
  unfold adaptiveScore gapAt shortfall deficit
  omega

private theorem sum_value (j : Slice) (m : ℤ) (S : Finset (Fin 147))
    (c t e : Fin 147 → ℤ) :
    (∑ y ∈ S, j.value m (c y) (t y) (e y)) =
      j.value m (∑ y ∈ S, c y) (∑ y ∈ S, t y) (∑ y ∈ S, e y) := by
  by_cases hit : m < j.r
  · simp only [Slice.value,if_pos hit,sum_add_distrib,sum_sub_distrib,← mul_sum]
  · simp only [Slice.value,if_neg hit,sum_const_zero]

private theorem add_value (j : Slice) (m c t e a b : ℤ) :
    j.value m c t e + j.value m a b 0 = j.value m (c+a) (t+b) e := by
  unfold Slice.value
  split <;> ring

/-- Split the host sum exactly at the selected prefix. The terminal vertex
is in T, hence it contributes no suffix excess. -/
private theorem sum_slice (sub : univ \ T ⊆ liveSet G univ) (j : Slice) (m : ℤ)
    (D : Fin 147 → Finset (Fin 147)) :
    (∑ y ∈ liveSet G univ, j.row m (cutRow G y) (decide (y ∉ T))
      (extraAt G (D y) y) (into (bare G) (D y) y)) =
    let A := early 19 G T D j.r
    let late := ∑ x ∈ (univ \ T) \ A, 2*extraAt G (D x) x
    let c := (∑ y ∈ liveSet G univ \ A, max 0 (liveCapacity 19 G (j.r-1) y)) + 8*(A.card:ℤ)
    let t := (∑ y ∈ liveSet G univ \ A, (extraAt G univ y - weight 19 G j.r y)) +
      (∑ x ∈ A, into (bare G) (liveSet G univ) x) + 8*(A.card:ℤ)
    j.value m c t late := by
  let A := early 19 G T D j.r
  let S := liveSet G univ
  let cost := fun y => j.row m (cutRow G y) (decide (y ∉ T))
    (extraAt G (D y) y) (into (bare G) (D y) y)
  have inc : A ⊆ S := (filter_subset ..).trans sub
  have test (y : Fin 147) : y ∈ A ↔
      y ∉ T ∧ j.r ≤ 3*extraAt G (D y) y + 2*into (bare G) (D y) y - 22 := by
    simp only [A,early,mem_filter,mem_sdiff,mem_univ,true_and,peakAt,score_eq147]
  have start : (∑ y ∈ A, cost y) =
      j.value m (8*(A.card:ℤ)) ((∑ y ∈ A, into (bare G) S y) + 8*(A.card:ℤ)) 0 := by
    have eq : (∑ y ∈ A, cost y) =
        ∑ y ∈ A, j.value m 8 (8+into (bare G) S y) 0 := by
      apply sum_congr rfl
      intro y hy
      simp only [cost,Slice.row,Bool.and_eq_true,decide_eq_true_eq,if_pos ((test y).mp hy),
        row_a147,S]
    rw [eq,sum_value j m A (fun _ => 8) (fun y => 8+into (bare G) S y) (fun _ => 0)]
    rw [sum_add_distrib,sum_const,sum_const_zero,nsmul_eq_mul,mul_comm (A.card:ℤ),add_comm]
  have rest : (∑ y ∈ S \ A, cost y) =
      j.value m (∑ y ∈ S \ A, max 0 (liveCapacity 19 G (j.r-1) y))
        (∑ y ∈ S \ A, (extraAt G univ y - weight 19 G j.r y))
        (∑ y ∈ (univ \ T) \ A, 2*extraAt G (D y) y) := by
    let c := fun y => max 0 (liveCapacity 19 G (j.r-1) y)
    let t := fun y => extraAt G univ y - weight 19 G j.r y
    let e := fun y => if y ∉ T then 2*extraAt G (D y) y else 0
    have eq : (∑ y ∈ S \ A, cost y) = ∑ y ∈ S \ A, j.value m (c y) (t y) (e y) := by
      apply sum_congr rfl
      intro y hy
      obtain ⟨live,out⟩ := mem_sdiff.mp hy
      have skip := mt (test y).mpr out
      simp only [cost,Slice.row,Bool.and_eq_true,decide_eq_true_eq,if_neg skip,c,t,e,
        row_excess147 live,row_h147,row_b147,liveCapacity,weight,rawWeight,score_eq147]
      rfl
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

private theorem slice147 (s : Series 19 20 16 G T z D univ k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G 19) (sub : univ \ T ⊆ liveSet G univ)
    (low : ∀ y ∈ liveSet G T, -m ≤ adaptiveScore 19 G T y) (j : Slice) :
    j.value m (base147 k) (base147 k) (discount147 (supportSize G) k) ≤
      ∑ y ∈ liveSet G univ, j.row m (cutRow G y) (decide (y ∉ T))
        (extraAt G (D y) y) (into (bare G) (D y) y) := by
  rw [sum_slice sub j m D]
  dsimp only
  by_cases hit : m < j.r
  · have strict (y) (hy : y ∈ liveSet G T) : -j.r < adaptiveScore 19 G T y :=
      lt_of_lt_of_le (by omega) (low y hy)
    obtain ⟨c,t,cs,ts⟩ := threshold147 s h4 cap sub strict
    simp only [Slice.value,if_pos hit]
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left c (Int.natCast_nonneg j.c))
      (mul_le_mul_of_nonneg_left t (Int.natCast_nonneg j.t)))
      (mul_le_mul_of_nonneg_left cs (Int.natCast_nonneg j.cs)))
      (mul_le_mul_of_nonneg_left ts (Int.natCast_nonneg j.ts))
  · simp only [Slice.value,if_neg hit,le_refl]

/-- Any finite collection of these thresholds can be priced simultaneously.
All selected degrees and the terminal maximum refer to one series. -/
theorem cuts147 (s : Series 19 20 16 G T z D univ k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G 19) (sub : univ \ T ⊆ liveSet G univ)
    (low : ∀ y ∈ liveSet G T, -m ≤ adaptiveScore 19 G T y) (js : List Slice) :
    (js.map fun j => j.value m (base147 k) (base147 k) (discount147 (supportSize G) k)).sum ≤
      ∑ y ∈ liveSet G univ, (js.map fun j => j.row m (cutRow G y) (decide (y ∉ T))
        (extraAt G (D y) y) (into (bare G) (D y) y)).sum := by
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib]
    exact add_le_add (slice147 s h4 cap sub low j) ih

#print axioms cuts147
end
end Erdos151.Cap19
