import Crossing179
import GroupPrice21
import CutPrice21
import TerminalPrice21

/-! The inactive column cancels exactly. Only nonnegative credit is discarded. -/
namespace Erdos151.Cap21
open Erdos151.Cap19 (Slice Bounds)
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section
variable {n : ℕ}

variable {G : SimpleGraph (Fin n)} {T : Finset (Fin n)} {z : Fin n}
  {D : Fin n → Finset (Fin n)} {k : ℕ} {p a U m : ℤ}

def eligible179 (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (z : Fin n) (m : ℤ) :=
  (T.erase z ∩ liveSet G univ).filter fun y => 2*into (bare G) (univ \ liveSet G univ) y ≤ m+26

def cutSum21 (G : SimpleGraph (Fin n)) (T : Finset (Fin n))
    (D : Fin n → Finset (Fin n)) (b : Bid) (m : ℤ) (y : Fin n) :=
  (b.cuts.map fun j => row21 j m (cutRow G y) (decide (y ∉ T))
    (extraAt G (D y) y) (into (bare G) (D y) y)).sum

private theorem row_balance (s : Series 21 20 16 G T z D univ k p)
    (b : Bid) (m : ℤ) (y : Fin n) :
    groupPrice G T z D b m y =
      b.host (supportSize G) (cutRow G y) -
      (if y ∈ univ \ T.erase z then b.inactive*inactiveAt G y else 0) -
      (if y ∈ univ \ T.erase z then (b.paid:ℤ)*(16+2*extraAt G (D y) y+
        4*into (bare G) (D y) y) else 0) -
      (if y ∈ univ \ T then (b.energy:ℤ)*(2*extraAt G (D y) y) else 0) +
      (if y ∈ eligible179 G T z m then (b.reserve:ℤ) else 0) +
      (if y ∈ liveSet G univ then cutSum21 G T D b m y else 0) +
      (if y ∈ univ \ T.erase z then (b.crossing:ℤ)*(2*into (bare G) (D y) y -
        into (bare G) univ y - into (bare G) (univ \ liveSet G univ) y) else 0) := by
  unfold groupPrice
  by_cases live : y ∈ liveSet G univ
  · rw [if_pos live,host_live179 _ _ _ ((row_live179 G y).mpr live)]
    by_cases keep : y ∈ T.erase z
    · have mem := (mem_erase.mp keep).2
      have same (j : Slice) : row21 j m (cutRow G y) false (extraAt G (D y) y)
          (into (bare G) (D y) y) = row21 j m (cutRow G y) false 0 0 := by simp [row21]
      simp only [Bid.surv,eligible179,mem_filter,mem_inter,keep,live,mem_sdiff,
        mem_univ,mem,not_true_eq_false,and_false,true_and,if_false,if_true,
        cutSum21,decide_false,same,sub_zero,row_h179,add_zero]
    · simp only [Bid.selected,eligible179,mem_filter,mem_inter,keep,live,mem_sdiff,
        mem_univ,not_false_eq_true,true_and,false_and,if_false,if_true,
        cutSum21,decide_eq_true_eq,row_bill179,add_zero]
      rw [row_h179,row_b179]
  · have keep := s.outside179 (mem_sdiff.mpr ⟨mem_univ y,live⟩)
    have mem := (mem_erase.mp keep).2
    simp only [live,if_false,Bid.off,mem_sdiff,mem_univ,keep,mem,not_true_eq_false,
      and_false,eligible179,mem_filter,mem_inter,false_and,sub_zero,add_zero]

theorem balance_rows21 (s : Series 21 20 16 G T z D univ k p)
    (L : Ledger 21 20 16 G (T.erase z) k p a U) (b : Bid) (m : ℤ) :
    (∑ y, groupPrice G T z D b m y) =
      (∑ y, b.host (supportSize G) (cutRow G y)) -
      b.inactive*U - (b.paid:ℤ)*p -
      (b.energy:ℤ)*(∑ y ∈ univ \ T, 2*extraAt G (D y) y) +
      ((eligible179 G T z m).card:ℤ)*b.reserve +
      (∑ y ∈ liveSet G univ, cutSum21 G T D b m y) +
      (b.crossing:ℤ)*(∑ y ∈ univ \ T.erase z, (2*into (bare G) (D y) y -
        into (bare G) univ y - into (bare G) (univ \ liveSet G univ) y)) := by
  simp only [row_balance s b m,sum_add_distrib,sum_sub_distrib,sum_ite_mem,
    univ_inter,← mul_sum,L.bill,s.bill,sum_const,nsmul_eq_mul]

set_option maxHeartbeats 1210000 in
theorem balance179 {G : SimpleGraph (Fin 179)} {T : Finset (Fin 179)} {z : Fin 179}
    {D : Fin 179 → Finset (Fin 179)} (s : Series 21 20 16 G T z D univ k p)
    (L : Ledger 21 20 16 G (T.erase z) k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    (low : ∀ y ∈ liveSet G T, -m ≤ adaptiveScore 21 G T y)
    (many : 19 ≤ (eligible179 G T z m).card) (b : Bid) :
    b.target (supportSize G) k m ≤ (∑ y, groupPrice G T z D b m y) +
      (-(b.paid:ℤ)*(graphWidth G-p-2*a) -
        b.inactive*(loadOn G univ (univ \ activeSet G)-U)) := by
  have sub : univ \ T ⊆ liveSet G univ :=
    (sdiff_subset_sdiff (Subset.refl _) (erase_subset z T)).trans L.pool.active
  have root := host179_actual L h4 cap
  have host := host_bound179 b root
  have excess := (suffix179 s h4 cap (length179 s) sub).2
  rw [energy_root] at excess
  rw [show ((univ : Finset (Fin 179)) \ univ).card = 0 by simp,
    Nat.cast_zero,mul_zero,add_zero] at excess
  have cross := mul_nonneg (Int.natCast_nonneg b.crossing) s.crossing21
  have paid := mul_nonneg (Int.natCast_nonneg b.paid) (accounting L.walk).2.2.1
  have bonus := mul_le_mul_of_nonneg_right
    (show (19:ℤ) ≤ (eligible179 G T z m).card by exact_mod_cast many)
    (Int.natCast_nonneg b.reserve)
  have extra := mul_le_mul_of_nonneg_left root.energy (Int.natCast_nonneg b.root)
  have time := mul_le_mul_of_nonneg_left excess (Int.natCast_nonneg b.energy)
  have cuts := cuts179 s h4 cap sub low b.cuts
  rw [balance_rows21 s L]
  unfold Bid.target cutSum21
  unfold base179 at *
  simp only [add_mul,mul_sub,neg_mul,mul_left_comm (b.paid:ℤ) 2,mul_comm (b.reserve:ℤ) 19] at host time ⊢
  omega

#print axioms balance179
end
end Erdos151.Cap21
