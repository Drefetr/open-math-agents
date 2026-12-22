import order67_lean.master.MixedSh
import order67_lean.master.MixedFee

/-! Every high is pure when the width lies in the second window.
Use the simultaneous omission gain only on the designated excess level. -/
namespace Erdos151.Order67.Master.PriceRoot33
open Reduction Exterior41 Lower33 LowerPrices
open scoped Classical
variable {G : Host}

theorem high_fee (f : Facts G) (_stop : NoSigning G) (_done : Complete G)
    (_h33 : Reduction.highCount G = 33) (p : Pure33 G)
    (tables : ShortTables) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (g : Bool) (gg : g = true → Gains33 G) (v : V) (hv : high G v) :
    4 * (ComparisonFloors.val Selection32.reduced12 (66-degree G v) : Int) +
      (if Selection.r G v = 0 then min (0 : Int)
        (4 * (ComparisonFloors.val Selection32.reduced12 (65-degree G v) : Int) + 16 -
          4 * (ComparisonFloors.val Selection32.reduced12 (66-degree G v) : Int))
       else if g then 2 * omitGain (2 * (Selection.r G v : Int) - 5) else 0) +
      2 * neighbours (Selection.bareNet G)
        (fun y => (degree G y : Int) + Reduction.bareDegree G y) v ≤ Selection.width G := by
  have off : ¬ active G v := fun h => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap h) hv
  have hi := p.levels
  unfold quiet33 at hi
  have size := p.size
  have cost := pure_charge f (by omega) (by omega) tables nine ten (p.pure v off)
  simp only [minimum12,Nat.sub_zero,show 66 - degree G v - 1 = 65 - degree G v by omega] at cost
  by_cases hit : Selection.r G v = 0
  · rw [if_pos hit] at cost ⊢
    omega
  rw [if_neg hit] at cost ⊢
  split
  · rename_i hg
    rw [pure_neighbours (p.pure v off)]
    exact gg hg v hv (by omega)
  omega

private theorem qfee (b : Nat) (h : b ≤ 13) : 14 * (b : Int) ≤ 138 + fee28 b := by
  have test : (List.range 14).all (fun t => decide (14 * (t : Int) ≤ 138 + fee28 t)) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp test b (List.mem_range.mpr (by omega)))

private theorem loss_at {e d : Int} (t : quiet33 e (d-e)) (lo : e ≤ d) : loss32 e d = 546 := by
  unfold quiet33 at t
  rcases t with ⟨rfl,u⟩ | ⟨rfl,u⟩
  · have eq : d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22 := by omega
    rcases eq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have eq : d = 20 ∨ d = 21 := by omega
  rcases eq with rfl|rfl <;> decide +kernel

theorem width_ceiling (f : Facts G) (p : Pure33 G) : Selection.width G ≤ 1452 := by
  have sum : Exterior41.total (fun _ => 13) = 871 := by decide +kernel
  have upper : twice G ≤ 871 := by
    rw [← sum_degree,← sum]
    exact Exterior41.total_le fun v => Int.ofNat_le.mpr (degree_le f.free f.cap v)
  have h := pure_width f.free p
  have e := f.bottom
  have := twice_edges G
  omega

theorem width_floor (f : Facts G) (stop : NoSigning G) (p : Pure33 G)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    1341 ≤ Selection.width G := by
  have lo := f.bottom
  have hi := p.levels
  unfold quiet33 at hi
  have size := p.size
  have bill := fee_bound f stop (by omega) (by omega) nine ten
  rw [loss_at p.levels (internal_le_debt f.free f.cap)] at bill
  have flat : Exterior41.total (fun _ => 138) = 9246 := by decide +kernel
  have l : 7 * Selection.width G + 7 * twice (marked G) ≤
      9246 + 44 * (supportSize G : Int) + Exterior41.total (fun v => fee28 (Reduction.bareDegree G v)) := by
    unfold Selection.width supportSize
    rw [← sum_degree,← flat,← indicator]
    simp only [← total_mul,← total_add]
    apply Exterior41.total_le
    intro v
    have := degree_le f.free f.cap v
    have := degree_split G v
    have := qfee (Reduction.bareDegree G v) (by omega)
    by_cases a : active G v
    · rw [keep,if_pos a]
      have : 0 ≤ fee28 (Reduction.bareDegree G v) := by
        have u := WitnessCore.active_low f.free f.cap a
        have t : (List.range 6).all (fun i => decide (0 ≤ fee28 i)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp t _ (List.mem_range.mpr (by omega)))
      omega
    rw [keep,if_neg a]
    have := p.pure v a
    omega
  have marked_count := marked_cut_size f.free stop (by rw [p.noCross]; decide)
  have := p.noCross
  omega

end Erdos151.Order67.Master.PriceRoot33
