import Crossing162
import GroupPrice20
import CutPrice20
import TerminalPrice20

/-! The inactive column cancels exactly. Only nonnegative credit is discarded. -/
namespace Erdos151.Cap20
open Erdos151.Cap19 (Slice Bounds)
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {G : SimpleGraph (Fin 162)} {T : Finset (Fin 162)} {z : Fin 162}
  {D : Fin 162 → Finset (Fin 162)} {k : ℕ} {p a U m : ℤ}

def eligible162 (G : SimpleGraph (Fin 162)) (T : Finset (Fin 162)) (z : Fin 162) (m : ℤ) :=
  (T.erase z ∩ liveSet G univ).filter fun y => 2*into (bare G) (univ \ liveSet G univ) y ≤ m+24

private def cutSum (G : SimpleGraph (Fin 162)) (T : Finset (Fin 162))
    (D : Fin 162 → Finset (Fin 162)) (b : Bid) (m : ℤ) (y : Fin 162) :=
  (b.cuts.map fun j => row20 j m (cutRow G y) (decide (y ∉ T))
    (extraAt G (D y) y) (into (bare G) (D y) y)).sum

private theorem row_balance (s : Series 20 20 16 G T z D univ k p)
    (b : Bid) (m : ℤ) (y : Fin 162) :
    groupPrice G T z D b m y =
      b.host (supportSize G) (cutRow G y) -
      (if y ∈ univ \ T.erase z then b.inactive*inactiveAt G y else 0) -
      (if y ∈ univ \ T.erase z then (b.paid:ℤ)*(16+2*extraAt G (D y) y+
        4*into (bare G) (D y) y) else 0) -
      (if y ∈ univ \ T then (b.energy:ℤ)*(2*extraAt G (D y) y) else 0) +
      (if y ∈ eligible162 G T z m then (b.reserve:ℤ) else 0) +
      (if y ∈ liveSet G univ then cutSum G T D b m y else 0) +
      (if y ∈ univ \ T.erase z then (b.crossing:ℤ)*(2*into (bare G) (D y) y -
        into (bare G) univ y - into (bare G) (univ \ liveSet G univ) y) else 0) := by
  unfold groupPrice
  by_cases live : y ∈ liveSet G univ
  · rw [if_pos live,host_live162 _ _ _ ((row_live162 G y).mpr live)]
    by_cases keep : y ∈ T.erase z
    · have mem := (mem_erase.mp keep).2
      have same (j : Slice) : row20 j m (cutRow G y) false (extraAt G (D y) y)
          (into (bare G) (D y) y) = row20 j m (cutRow G y) false 0 0 := by simp [row20]
      simp only [Bid.surv,eligible162,mem_filter,mem_inter,keep,live,mem_sdiff,
        mem_univ,mem,not_true_eq_false,and_false,true_and,if_false,if_true,
        cutSum,decide_false,same,sub_zero,row_h162,add_zero]
    · simp only [Bid.selected,eligible162,mem_filter,mem_inter,keep,live,mem_sdiff,
        mem_univ,not_false_eq_true,true_and,false_and,if_false,if_true,
        cutSum,decide_eq_true_eq,row_bill162,add_zero]
      rw [row_h162,row_b162]
  · have keep := s.outside162 (mem_sdiff.mpr ⟨mem_univ y,live⟩)
    have mem := (mem_erase.mp keep).2
    simp only [live,if_false,Bid.off,mem_sdiff,mem_univ,keep,mem,not_true_eq_false,
      and_false,eligible162,mem_filter,mem_inter,false_and,sub_zero,add_zero]

private theorem balance (s : Series 20 20 16 G T z D univ k p)
    (L : Ledger 20 20 16 G (T.erase z) k p a U) (b : Bid) (m : ℤ) :
    (∑ y, groupPrice G T z D b m y) =
      (∑ y, b.host (supportSize G) (cutRow G y)) -
      b.inactive*U - (b.paid:ℤ)*p -
      (b.energy:ℤ)*(∑ y ∈ univ \ T, 2*extraAt G (D y) y) +
      ((eligible162 G T z m).card:ℤ)*b.reserve +
      (∑ y ∈ liveSet G univ, cutSum G T D b m y) +
      (b.crossing:ℤ)*(∑ y ∈ univ \ T.erase z, (2*into (bare G) (D y) y -
        into (bare G) univ y - into (bare G) (univ \ liveSet G univ) y)) := by
  simp only [row_balance s b m,sum_add_distrib,sum_sub_distrib,sum_ite_mem,
    univ_inter,← mul_sum,L.bill,s.bill,sum_const,nsmul_eq_mul]

set_option maxHeartbeats 1200000 in
theorem balance162 (s : Series 20 20 16 G T z D univ k p)
    (L : Ledger 20 20 16 G (T.erase z) k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G 20)
    (low : ∀ y ∈ liveSet G T, -m ≤ adaptiveScore 20 G T y)
    (many : 19 ≤ (eligible162 G T z m).card) (b : Bid) :
    b.target (supportSize G) k m ≤ (∑ y, groupPrice G T z D b m y) +
      (-(b.paid:ℤ)*(graphWidth G-p-2*a) -
        b.inactive*(loadOn G univ (univ \ activeSet G)-U)) := by
  have sub : univ \ T ⊆ liveSet G univ :=
    (sdiff_subset_sdiff (Subset.refl _) (erase_subset z T)).trans L.pool.active
  have root := host162_actual L h4 cap
  have host := host_bound162 b root
  have excess := (suffix162 s h4 cap (length162 s) sub).2
  rw [energy_root] at excess
  rw [show ((univ : Finset (Fin 162)) \ univ).card = 0 by simp,
    Nat.cast_zero,mul_zero,add_zero] at excess
  have cross := mul_nonneg (Int.natCast_nonneg b.crossing) s.crossing
  have paid := mul_nonneg (Int.natCast_nonneg b.paid) (accounting L.walk).2.2.1
  have bonus := mul_le_mul_of_nonneg_right
    (show (19:ℤ) ≤ (eligible162 G T z m).card by exact_mod_cast many)
    (Int.natCast_nonneg b.reserve)
  have extra := mul_le_mul_of_nonneg_left root.energy (Int.natCast_nonneg b.root)
  have time := mul_le_mul_of_nonneg_left excess (Int.natCast_nonneg b.energy)
  have cuts := cuts162 s h4 cap sub low b.cuts
  rw [balance s L]
  unfold Bid.target cutSum
  unfold base162 at *
  simp only [add_mul,mul_sub,neg_mul,mul_left_comm (b.paid:ℤ) 2,mul_comm (b.reserve:ℤ) 19] at host time ⊢
  omega

#print axioms balance162
end
end Erdos151.Cap20
