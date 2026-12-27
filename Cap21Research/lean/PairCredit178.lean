import PairFit178
import HostPrice21
import Crossing179

/-! The payment left over at a deletion splits into marks to initially
inactive vertices and missed marks within the initial support. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap19 (Bounds)
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p a U : ℤ} {G : SimpleGraph (Fin n)}
  {T P : Finset (Fin n)} {z : Fin n} {D : Fin n → Finset (Fin n)}

private theorem creditSum (s : Series C q β G T z D P k p) :
    residual G P = residual G (T.erase z) + p +
      2 * ∑ y ∈ P \ T.erase z, creditAt G (D y) y := by
  induction s with
  | stop hz lo en eq =>
    rw [show T \ T.erase z = {z} by ext y; by_cases h : y = z <;> simp [h,hz.mem],
      sum_singleton,eq]
    exact (pay_step hz).2.2
  | @step P l x b hx least eq next ih =>
    have h : x ∈ P \ T.erase z := mem_sdiff.mpr ⟨hx.mem,fun i =>
      (mem_erase.mp (next.last.1 (mem_erase.mp i).2)).1 rfl⟩
    rw [← add_sum_erase _ _ h,show (P \ T.erase z).erase x = P.erase x \ T.erase z by
      ext; simp; tauto,eq,(pay_step hx).2.2,ih]
    ring

theorem splitCredit (s : Series C q β G T z D univ k p)
    (L : Ledger C q β G (T.erase z) k p a U) :
    a = (∑ x ∈ univ \ T.erase z, missed G (D x) x) +
      ∑ x ∈ univ \ T.erase z, ((cutRow G x).r : ℤ) := by
  have h := creditSum s
  rw [residual_root_eq_graphWidth] at h
  have pay := L.width
  rw [← sum_add_distrib]
  refine Eq.trans (b := ∑ x ∈ univ \ T.erase z, creditAt G (D x) x) (by omega) ?_
  apply sum_congr rfl
  intro x hx
  have sub := s.inactiveRemain.trans ((erase_subset z T).trans (s.chosen hx).1)
  have split : into (markedGraph G) (D x ∩ activeSet G) x +
      into (markedGraph G) (activeSet G)ᶜ x = into (markedGraph G) (D x) x := by
    rw [show D x ∩ activeSet G = D x \ (activeSet G)ᶜ by ext; simp]
    exact sum_sdiff sub
  have hr : ((cutRow G x).r : ℤ) = into (markedGraph G) (activeSet G)ᶜ x := by
    rw [row_r,into_card]; rfl
  rw [creditAt,missed,hr,← split]
  ring

theorem funding (s : Series C q β G T z D univ k p)
    (L : Ledger C q β G (T.erase z) k p a U) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (seven : (Trial.record G T z D (fun i => graphDegree (side (untrimmed good) i))).seven.Fits)
    {d : Direction} (fund : d.funded) :
    (d.penalty:ℤ)*(Trial.record G T z D
      (fun i => graphDegree (side (untrimmed good) i))).seven.bare +
        (∑ x ∈ univ \ T.erase z, d.fee (cutRow G x)) ≤
      (d.b.paid:ℤ)*(2*a) +
        (d.b.crossing:ℤ)*(∑ y ∈ univ \ T.erase z, (2*into (bare G) (D y) y -
          into (bare G) univ y - into (bare G) (univ \ liveSet G univ) y)) := by
  let t := Trial.record G T z D (fun i => graphDegree (side (untrimmed good) i))
  have outside : 0 ≤ t.seven.outside := sum_nonneg fun _ _ => le_max_left _ _
  have nn : 0 ≤ t.seven.slack2 := (by omega : 0 ≤ 2*t.seven.outside).trans seven.1
  have cross : 0 ≤ t.seven.crossing := by
    rw [show t.seven.crossing = _ from Trial.crossing_record s _]
    exact sum_nonneg fun _ _ => into_nonneg _ _ _
  have split : 2*a = t.seven.slack2 +
      2*(∑ x ∈ univ \ T.erase z, ((cutRow G x).r : ℤ)) := by
    rw [splitCredit s L,show t.seven.slack2 = _ from Trial.slack_record s good,mul_add]
  have eq : (∑ y ∈ univ \ T.erase z, (2*into (bare G) (D y) y -
      into (bare G) univ y - into (bare G) (univ \ liveSet G univ) y)) = t.seven.crossing := by
    simp only [← row_b179,← row_h179]
    rw [s.bareCrossing,show t.seven.crossing = _ from Trial.crossing_record s _]
  have pay := mul_le_mul_of_nonneg_right
    (show (d.penalty:ℤ) ≤ 2*d.b.paid by exact_mod_cast fund.1) nn
  have price := mul_le_mul_of_nonneg_right
    (show 2*(d.penalty:ℤ) ≤ d.b.crossing by exact_mod_cast fund.2) cross
  have gap := mul_le_mul_of_nonneg_left seven.2.1 (Int.natCast_nonneg d.penalty)
  simp only [Direction.fee,← mul_sum,split,eq]
  dsimp only [t] at *
  linarith only [gap,pay,price]

#print axioms splitCredit
#print axioms funding
end
end Erdos151.Cap21.Paired
