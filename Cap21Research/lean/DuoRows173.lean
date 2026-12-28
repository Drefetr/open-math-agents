import DuoFit173
/-! Sum the individual charges at the actual last peak. -/
namespace Erdos151.Cap21.Nested.Duo
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section


open Erdos151.Cap21.Priority
open Reach (cost large)
open Erdos151.Cap19 (Bounds)
open private Erdos151.Cap21.Priority.chosen_sub from PriorityRows175

variable {n : ℕ}

def value (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (z : Fin n)
    (D : Fin n → Finset (Fin n)) (b : Offer) (m : ℤ) (y : Fin n) :=
  charge G T z D b.dir m y + bonus b (cutRow G y) + (if y = z then endGain b (cutRow G y) else 0)

variable {G : SimpleGraph (Fin n)} {T : Finset (Fin n)}
  {z : Fin n} {D : Fin n → Finset (Fin n)} {k : ℕ} {p m : ℤ}
  {b : Offer} {l : Bounds}

theorem charge_bound (s : Run 21 20 16 G T z D univ k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) (fit : Fits b (supportSize G) k m l)
    (allowed : ∀ y ∈ activeSet G, b.window.allows (cutRow G y))
    (pre : ∀ x ∈ univ \ T, m ≤ levelAt 21 G D x) (last : levelAt 21 G D z = m) :
    (∑ y, value G T z D b m y) +
      (∑ y ∈ T.erase z ∩ liveSet G univ, Reach.cost b.dir (cutRow G y) (into (bare G) (T.erase z) y)) -
      (∑ y ∈ univ \ T.erase z, b.dir.toDirection.fee (cutRow G y)) ≤
      ((supportSize G-(k+1):ℕ):ℤ)*l.stay + (k:ℤ)*l.pre + l.last +
      ((n-supportSize G:ℕ):ℤ)*l.idle := by
  let f := fun y => value G T z D b m y +
    (if y ∈ T.erase z ∩ liveSet G univ then Reach.cost b.dir (cutRow G y) (into (bare G) (T.erase z) y) else 0) -
    (if y ∈ univ \ T.erase z then b.dir.toDirection.fee (cutRow G y) else 0)
  have valid := validRow179 h4 cap
  have use (y) (hy : (cutRow G y).live = true) := allowed y
    (by rw [← root_live];exact (row_live179 G y).mp hy)
  have zlive : z ∈ liveSet G univ :=
    (Erdos151.Cap21.Priority.chosen_sub s) (mem_sdiff.mpr ⟨mem_univ z,notMem_erase z T⟩)
  have inactive : (∑ y ∈ univ \ liveSet G univ, f y) ≤
      ∑ _y ∈ univ \ liveSet G univ, l.idle := by
    apply sum_le_sum
    intro y hy
    have inactive := (mem_sdiff.mp hy).2
    have ne : y ≠ z := fun h => inactive (h ▸ zlive)
    have keep := s.outside179 hy
    simp only [f, value, charge, ne, mem_inter, mem_sdiff, inactive, keep,
      and_false,not_true_eq_false,if_false,add_zero,sub_zero]
    apply fit.off _ (valid y)
    exact Bool.eq_false_iff.mpr (mt (row_live179 G y).mp inactive)
  have surv : (∑ y ∈ T.erase z ∩ liveSet G univ, f y) ≤
      ∑ _y ∈ T.erase z ∩ liveSet G univ, l.stay := by
    apply sum_le_sum
    intro y hy
    obtain ⟨hs,hl⟩ := mem_inter.mp hy
    simp only [f,value,charge, (mem_erase.mp hs).1,if_pos hl,if_pos hy,mem_sdiff,hs,add_zero,
      not_true_eq_false,and_false,if_false,sub_zero]
    apply fit.stay _ (valid y) ((row_live179 G y).mpr hl) (use y ((row_live179 G y).mpr hl))
    · rw [row_h179,root_live]
      exact into_mono _ s.inactiveRemain _
    · rw [row_b179]
      exact into_mono _ (subset_univ _) _
  have prior : (∑ y ∈ univ \ T, f y) ≤ ∑ _y ∈ univ \ T, l.pre := by
    apply sum_le_sum
    intro y hy
    have he := (mem_sdiff.mp hy).2
    have erased : y ∈ univ \ T.erase z :=
      mem_sdiff.mpr ⟨mem_univ y, fun mem => he (mem_erase.mp mem).2⟩
    obtain ⟨live,lo,hi,ext,top,score⟩ := Priority.label_bounds s h4 cap erased
    have gone : y ∉ T.erase z ∩ liveSet G univ := fun h => (mem_sdiff.mp erased).2 (mem_inter.mp h).1
    simp only [f,if_pos erased,if_neg gone,add_zero,value,charge,if_pos (Erdos151.Cap21.Priority.chosen_sub s erased),if_neg (mem_sdiff.mp erased).2,
      decide_eq_true he,show y ≠ z from fun h => he (h ▸ s.last.2.1.mem),if_false]
    exact fit.pre _ (valid y) live (use y live) _ _ lo hi ext top (score ▸ pre y hy) _
  have term : f z ≤ l.last := by
    have erased : z ∈ univ \ T.erase z := mem_sdiff.mpr ⟨mem_univ z,notMem_erase z T⟩
    obtain ⟨live,lo,hi,ext,top,score⟩ := Priority.label_bounds s h4 cap erased
    have gone : z ∉ T.erase z ∩ liveSet G univ := fun h => (mem_sdiff.mp erased).2 (mem_inter.mp h).1
    simp only [f,if_pos erased,if_neg gone,add_zero,value,charge,if_pos (Erdos151.Cap21.Priority.chosen_sub s erased),if_neg (mem_sdiff.mp erased).2,
      s.last.2.1.mem,not_true_eq_false,decide_false,if_true]
    have eq : selected b.dir m (cutRow G z) false (large G D z) (extraAt G (D z) z) (into (bare G) (D z) z) =
        selected b.dir m (cutRow G z) false false (extraAt G (D z) z) (into (bare G) (D z) z) := by simp [selected,slice]
    rw [eq]
    exact fit.last _ (valid z) live (use z live) _ _ lo hi ext top (score ▸ last)
  have split := sum_sdiff (f := f) (subset_univ (liveSet G univ))
  have act := sum_sdiff (f := f) (Erdos151.Cap21.Priority.chosen_sub s)
  have erased := add_sum_erase (univ \ T.erase z) f
    (mem_sdiff.mpr ⟨mem_univ z,notMem_erase z T⟩)
  rw [show liveSet G univ \ (univ \ T.erase z) = T.erase z ∩ liveSet G univ by
    ext y; simp only [mem_inter,mem_sdiff,mem_univ,true_and,not_not,and_comm]] at act
  rw [show (univ \ T.erase z).erase z = univ \ T by
    ext y; by_cases h : y = z <;> simp [h,s.last.2.1.mem]] at erased
  obtain ⟨io,st⟩ := Priority.class_counts s
  simp only [sum_const,nsmul_eq_mul,io,st,s.length] at inactive surv prior
  have eq : (∑ y, f y) = (∑ y, value G T z D b m y) +
      (∑ y ∈ T.erase z ∩ liveSet G univ, Reach.cost b.dir (cutRow G y) (into (bare G) (T.erase z) y)) -
      (∑ y ∈ univ \ T.erase z, b.dir.toDirection.fee (cutRow G y)) := by
    simp only [f,sum_sub_distrib,sum_add_distrib,sum_ite_mem,univ_inter]
  rw [← eq]
  linarith only [inactive,surv,prior,term,split,act,erased]


#print axioms charge_bound
end
end Erdos151.Cap21.Nested.Duo
