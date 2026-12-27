import Balance179
import PairCredit178

/-! Keep the full marked credit and bare crossing in the lower bound.
    Reuse the 179 columns by shifting the target once per active row. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap19 (Bounds)
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {G : SimpleGraph (Fin 178)} {T : Finset (Fin 178)} {z : Fin 178}
  {D : Fin 178 → Finset (Fin 178)} {k : ℕ} {p a U m : ℤ}

private theorem host178 (L : Ledger 21 20 16 G (T.erase z) k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) (b : Bid) :
    (b.paid:ℤ)*graphWidth G + b.inactive*loadOn G univ (univ \ activeSet G) +
      (b.f:ℤ)*(3*base179 k - 4*(supportSize G:ℤ)) + ((b.root:ℤ)+b.energy)*exc (J G) ≤
      ∑ y, b.host (supportSize G) (cutRow G y) := by
  have floor : ∀ Q, Witness G Q → 16 ≤ exc Q :=
    fun _ h => (Erdos151.Cap18.project_intrinsic16 h4 h).2
  have tri := walk_triangle_rank (β := 16) h4 L.walk (by decide) floor
  have roots := active_reserve_sum_rank covers21 h4 cap tri
  have shift (x : CutRow) : x.activeAt bill21 178 =
      x.activeAt bill21 179 + 4*x.count := by
    unfold CutRow.activeAt CutRow.activeCharge CutRow.count
    split <;> norm_num
    ring
  simp only [shift,sum_add_distrib,← mul_sum,count_live] at roots
  simp only [Bid.host,hostBase,sum_add_distrib,← mul_sum,bareFlow_zero,markFlow_zero,width_sum,
    inactive_width179,excess_live,mul_zero,zero_add]
  unfold base179
  have first := mul_le_mul_of_nonneg_left roots (Int.natCast_nonneg b.f)
  have second := mul_nonneg (Int.natCast_nonneg b.g) (inactive_reserve_sum_of covers21 h4 cap)
  have third := mul_nonneg (Int.natCast_nonneg b.h) (hit_at_sum covers21 h4 cap le_rfl)
  linarith only [first,second,third]

set_option maxHeartbeats 1500000 in
theorem lower (s : Series 21 20 16 G T z D univ k p)
    (L : Ledger 21 20 16 G (T.erase z) k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    (low : ∀ y ∈ liveSet G T, -m ≤ adaptiveScore 21 G T y)
    (many : 19 ≤ (eligible179 G T z m).card) (b : Bid) :
    target b (supportSize G) k m + (b.paid:ℤ)*(2*a) +
      (b.crossing:ℤ)*(∑ y ∈ univ \ T.erase z, (2*into (bare G) (D y) y -
        into (bare G) univ y - into (bare G) (univ \ liveSet G univ) y)) ≤
      (∑ y, groupPrice G T z D b m y) +
      (-(b.paid:ℤ)*(graphWidth G-p-2*a) -
        b.inactive*(loadOn G univ (univ \ activeSet G)-U)) := by
  have sub : univ \ T ⊆ liveSet G univ :=
    (sdiff_subset_sdiff (Subset.refl _) (erase_subset z T)).trans L.pool.active
  have host := host178 L h4 cap b
  obtain ⟨root,excess⟩ := suffix179 s h4 cap (length179 s) sub
  simp only [energy_root,show ((univ : Finset (Fin 178)) \ univ).card = 0 by simp,
    Nat.cast_zero,mul_zero,add_zero] at root excess
  have bonus := mul_le_mul_of_nonneg_right
    (show (19:ℤ) ≤ (eligible179 G T z m).card by exact_mod_cast many)
    (Int.natCast_nonneg b.reserve)
  have extra := mul_le_mul_of_nonneg_left root (Int.natCast_nonneg b.root)
  have time := mul_le_mul_of_nonneg_left excess (Int.natCast_nonneg b.energy)
  have cuts := cuts179 s h4 cap sub low b.cuts
  rw [balance_rows21 s L]
  unfold target Bid.target cutSum21
  linarith only [host,bonus,extra,time,cuts]

#print axioms lower
end
end Erdos151.Cap21.Paired
