import order67_lean.master.DebtBalance34
import order67_lean.master.DebtTop34
import order67_lean.master.Debt34W1339
import order67_lean.master.SpendBounds34
import order67_lean.master.CutBounds

/-! The lower and upper width bounds for a pure exterior with 34 highs
use neither a catalogue of points nor an initial cap on active debt. -/
namespace Erdos151.Order67.Master.Spend34
open Reduction Exterior41 Lower33 LowerPrices
open private qfee from order67_lean.master.PriceRoot33
open private grid_mono from order67_lean.master.Force32Walk
variable {G : Host}

theorem exterior_of_zero (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 34) (c : crossing G = 0) : Exterior G := by
  have pure : ∀ v, ¬ active G v → degree G v = Reduction.bareDegree G v := by
    have z := (exterior_mass f.free stop (show crossing G ≤ 7 by omega)).2.mpr c
    intro v off
    have no : ¬ support (marked G) v := by
      intro m
      have sm : count (fun y => y = v) ≤ count (exposed G) :=
        count_mono fun _ t => t.symm ▸ (show exposed G v from ⟨off,m⟩)
      rw [count_singleton] at sm
      omega
    have := mt WitnessCore.support_iff_degree_pos.mpr no
    have := degree_split G v
    omega
  obtain ⟨size,_,marks⟩ := pure_partition f.free f.cap done pure
  exact ⟨by omega,pure,c,marks⟩

/-- This price contains no root multipliers. Its width cap is valid across
all the excess levels and all degrees allowed by the exterior partition. -/
theorem debt_ceiling (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 34) (p : Exterior G)
    (hi : exc (J G) ≤ 22) :
    29*(Selection.width G - exc (J G)) + 96*debt G ≤ 41346 := by
  have sum : Exterior41.total (fun _ => 13) = 871 := by decide +kernel
  have upper : twice G ≤ 871 := by
    rw [← sum_degree,← sum]
    exact Exterior41.total_le fun v => Int.ofNat_le.mpr (degree_le f.free f.cap v)
  have ub : Selection.width G ≤ 2000 := by
    have := ambient_width G
    have := marked_cut_size f.free stop (show crossing G ≤ 7 by rw [p.noCross]; decide)
    have := f.bottom
    have := p.size
    have := p.noCross
    omega
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have := debt_balance f stop done h p src.pure (root a l f p hi) ub payTop
  omega

private theorem lower (f : Facts G) (stop : NoSigning G) (p : Exterior G)
    (hi : exc (J G) ≤ 22) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    1318 ≤ Selection.width G ∧ (debt G ≤ 26 → 1340 ≤ Selection.width G) := by
  have lo := f.bottom
  have size := p.size
  have bound := internal_le_debt f.free f.cap
  have top := debt_upper G
  have loss := grid_mono (d := debt G) (E := 22) (D := 165) lo (by decide) f.even (by decide)
    (by omega) (by decide) hi (by omega)
  have a : loss32 22 165 ≤ 998 := by decide +kernel
  have bill := fee_bound f stop (by omega) (by omega) nine ten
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
  refine ⟨by omega,?_⟩
  intro small
  have loss' := grid_mono (d := debt G) (E := 22) (D := 26) lo (by decide) f.even (by decide)
    (by omega) (by decide) hi small
  have b : loss32 22 26 = 546 := by decide +kernel
  omega

theorem debt_floor (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 34) (p : Exterior G)
    (hi : exc (J G) ≤ 22) :
    1340 ≤ Selection.width G := by
  obtain ⟨low,small⟩ := lower f stop p hi l.nine l.ten
  by_cases d : debt G ≤ 26
  · exact small d
  by_cases ub : Selection.width G ≤ 1339
  · obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
    have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
    have := debt_balance f stop done h p src.pure (root a l f p hi) ub pay1339
    omega
  omega

end Erdos151.Order67.Master.Spend34
