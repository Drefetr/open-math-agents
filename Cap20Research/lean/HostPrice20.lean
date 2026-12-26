import Bid162

/-!
Connect the local degree labels to the host rows. The two contact flows
cancel exactly, so the corresponding signed prices need no sign condition.
-/
namespace Erdos151.Cap20
open Erdos151.Cap19 (Slice Bounds)
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive
open scoped Classical
noncomputable section

variable {G : SimpleGraph (Fin 162)} {k : ℕ} {y : Fin 162}

theorem row_live162 (G : SimpleGraph (Fin 162)) (y : Fin 162) :
    (cutRow G y).live = true ↔ y ∈ liveSet G univ := by
  rw [root_live,mem_activeSet]
  exact decide_eq_true_iff

theorem row_m162 (G : SimpleGraph (Fin 162)) (y : Fin 162) :
    ((cutRow G y).m : ℤ) = into (markedGraph G) univ y := by
  rw [into_card]
  exact congrArg Nat.cast (mark_univ G y).symm

theorem row_b162 (G : SimpleGraph (Fin 162)) (y : Fin 162) :
    ((cutRow G y).b : ℤ) = into (bare G) univ y := by
  rw [into_card]
  rfl

theorem row_a162 (G : SimpleGraph (Fin 162)) (y : Fin 162) :
    ((cutRow G y).a : ℤ) = into (bare G) (liveSet G univ) y := by
  rw [root_live,into_card]
  rfl

theorem row_q162 (G : SimpleGraph (Fin 162)) (y : Fin 162) :
    ((cutRow G y).q : ℤ) = into (markedGraph G) (liveSet G univ) y := by
  rw [root_live,into_card]
  rfl

theorem row_h162 (G : SimpleGraph (Fin 162)) (y : Fin 162) :
    ((cutRow G y).h : ℤ) = into (bare G) (univ \ liveSet G univ) y := by
  rw [root_live,row_h,into_card]
  rfl

theorem row_r162 (G : SimpleGraph (Fin 162)) (y : Fin 162) :
    ((cutRow G y).r : ℤ) = into (markedGraph G) (univ \ liveSet G univ) y := by
  rw [root_live,row_r,into_card]
  rfl

theorem row_excess162 (hy : y ∈ liveSet G univ) :
    (cutRow G y).excess = extraAt G univ y := by
  rw [CutRow.excess,if_pos ((row_live162 G y).mpr hy),row_q162,extraAt]

theorem row_bill162 (G : SimpleGraph (Fin 162)) (y : Fin 162) :
    2*((cutRow G y).h : ℤ)+(cutRow G y).r = inactiveAt G y := by
  rw [row_h162,row_r162,root_live,inactiveAt_eq,weighted]

theorem row_width162 (G : SimpleGraph (Fin 162)) (y : Fin 162) :
    (cutRow G y).width = weighted G univ y := by
  simp only [CutRow.width,CutRow.d,Nat.cast_add,row_m162,row_b162,weighted]
  omega

private theorem inactive_width162 (G : SimpleGraph (Fin 162)) :
    (∑ y, if (cutRow G y).live then (0:ℤ) else (cutRow G y).width) =
      loadOn G univ (univ \ activeSet G) := by
  simp only [row_width162,row_live162,root_live,loadOn]
  rw [sum_ite,sum_const_zero,zero_add]
  congr 1
  ext
  simp

/-- Every actual vertex lies in the finite row domain. -/
theorem validRow162 (h4 : G.CliqueFree 4) (cap : graphCap G 20) (y : Fin 162) :
    ValidRow (cutRow G y) := by
  have bareBound := into_mono (bare G) (subset_univ (liveSet G univ)) y
  have markBound := into_mono (markedGraph G) (subset_univ (liveSet G univ)) y
  rw [← row_b162,← row_a162] at bareBound
  rw [← row_m162,← row_q162] at markBound
  refine ⟨not_one G y,?_,Int.ofNat_le.mp bareBound,Int.ofNat_le.mp markBound,?_⟩
  · rw [row_degree]
    exact degree_cap h4 cap y
  · intro live
    have hy := (row_live162 G y).mp live
    rw [root_live] at hy
    exact eight_active h4 (mem_activeSet.mp hy)

/-- The two support-dependent charges vanish on every active row. -/
theorem host_live162 (b : Bid) (s : ℕ) (x : CutRow) (live : x.live = true) :
    b.host s x = b.host 0 x := by
  simp only [Bid.host,hostBase,CutRow.inactiveAt,CutRow.inactiveCharge,CutRow.hitAt,
    CutRow.hitCharge,live,if_true]

/-- Host prices against the three lower bounds, the two cancellations
and the exact total width, inactive load and initial energy. -/
theorem host_bound162 (b : Bid) (rows : Host162 G k (supportSize G)) :
    (b.paid:ℤ)*graphWidth G + b.inactive*loadOn G univ (univ \ activeSet G) +
      (b.f:ℤ)*(3*base162 k) + ((b.root:ℤ)+b.energy)*exc (J G) ≤
      ∑ y, b.host (supportSize G) (cutRow G y) := by
  simp only [Bid.host,hostBase,sum_add_distrib,← mul_sum,rows.bare,rows.mark,rows.width,
    inactive_width162,rows.excess,mul_zero,zero_add]
  unfold base162
  have first := mul_le_mul_of_nonneg_left rows.roots (Int.natCast_nonneg b.f)
  have second := mul_nonneg (Int.natCast_nonneg b.g) rows.reverse
  have third := mul_nonneg (Int.natCast_nonneg b.h) rows.hits
  linarith only [first,second,third]

#print axioms validRow162
#print axioms row_bill162
#print axioms host_live162
#print axioms host_bound162
end
end Erdos151.Cap20
