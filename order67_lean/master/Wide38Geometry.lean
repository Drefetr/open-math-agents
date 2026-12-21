import order67_lean.master.Range36

/-! Split all twenty-nine lows, including inactive ones, from the mixed
and pure highs. A lower bound on debt applies to the full set of
lows and simultaneously subtracts from its total width. -/
namespace Erdos151.Order67.Master.Wide38
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
open Small35 (low lows)
open Wide36 (core mixed mark positive support_core)
local notation "sumV" => Exterior41.total
variable {G : Host} {ia m : Nat} {z : Int}

structure Data (G : Host) (m : Nat) (z : Int) : Prop where
  hi : Reduction.highCount G = 38
  common : ∃ v, ∀ Q, Witness G Q → support Q v
  able : ∀ x, 2 ≤ low G x → Colourable (inherited G (highExterior G x))
  countM : count (mixed G) = m
  countC : count (core G) = 29+m
  paid : z ≤ sumV (fun v => keep (lows G v) (5-(Reduction.bareDegree G v:Int)))
  light : sumV (fun v => keep (core G v) (Small35.weight G v)) ≤ 522-z+21*(m:Int)
  bottom : 0 ≤ Selection.width G
  top : Selection.width G ≤ 1510-z

theorem geometry (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (hi : Reduction.highCount G = 38)
    (common : ∃ v, ∀ Q, Witness G Q → support Q v)
    (able : ∀ x, 2 ≤ low G x → Colourable (inherited G (highExterior G x)))
    (cnt : count (Initial34.mixed G) = m)
    (debit : z ≤ debt G) : Data G m z := by
  have k := f.free
  have cap := f.cap
  have gap := crossing_identity k
  have fullBound := full_le_debt k cap
  have act (v) (a : active G v) : ¬ high G v :=
    Nat.not_lt_of_ge (WitnessCore.active_low k cap a)
  have mx : count (mixed G) = m := by
    have h : mixed G = Initial34.mixed G := by
      funext v
      exact propext (and_congr_right fun _ => support_core G v)
    rw [h,cnt]
  have coreCount : count (core G) = 29+m := by
    have size : count (lows G) + count (high G) = 67 := by
      refine Eq.trans ?_ (count_all 67)
      refine Nat.le_antisymm (count_disjoint_le (fun _ _ => trivial) (fun _ _ => trivial)
        (fun _ a h => a h)) (count_cover_le fun x _ => (Classical.em (high G x)).symm)
    have split : count (core G) = count (lows G) + count (mixed G) := by
      refine Nat.le_antisymm (count_cover_le ?_) (count_disjoint_le (positive k cap done)
        (fun _ h => h.2) (fun _ a h => a h.1))
      intro x h
      by_cases u : high G x
      · exact .inr ⟨u,h⟩
      exact .inl u
    change count (high G) = 38 at hi
    omega
  have paid : z ≤ sumV (fun v => keep (lows G v) (5-(Reduction.bareDegree G v:Int))) := by
    rw [debt_eq] at debit
    apply Int.le_trans debit
    apply Exterior41.total_le
    intro v
    by_cases h : active G v
    · simp [keep,lows,h,act v h]
    by_cases hv : high G v
    · simp [keep,lows,h,hv]
    change ¬ 6 ≤ Reduction.bareDegree G v at hv
    simp [keep,lows,h,high,hv]
    omega
  have lc : count (lows G) = 29 := by
    have size : count (lows G) + count (high G) = 67 := by
      refine Eq.trans ?_ (count_all 67)
      refine Nat.le_antisymm (count_disjoint_le (fun _ _ => trivial) (fun _ _ => trivial)
        (fun _ a h => a h)) (count_cover_le fun x _ => (Classical.em (high G x)).symm)
    change count (high G) = 38 at hi
    omega
  have light : sumV (fun v => keep (core G v) (Small35.weight G v)) ≤ 522-z+21*(m:Int) := by
    have le : sumV (fun v => keep (core G v) (Small35.weight G v)) +
          sumV (fun v => keep (lows G v) (5-(Reduction.bareDegree G v:Int))) ≤
        (count (lows G):Int)*18 + (count (mixed G):Int)*21 := by
      rw [← total_keep,← total_keep,← total_add,← total_add]
      apply Exterior41.total_le
      intro v
      have := degree_split G v
      have := degree_le k cap v
      unfold Small35.weight
      by_cases h : high G v
      · by_cases p : core G v
        · have := mark k stop v p
          simp [keep,h,p,lows,mixed]
          omega
        simp [keep,mixed,h,p,lows]
      simp [keep,mixed,h,lows,positive k cap done v h]
      omega
    omega
  refine ⟨hi,common,able,mx,coreCount,paid,light,?_,?_⟩
  · rw [← total_zero]
    apply Exterior41.total_le
    intro v
    omega
  have le : Selection.width G ≤ sumV (fun v => keep (core G v) (Small35.weight G v)) +
      (count (high G):Int)*26 - (count (mixed G):Int)*26 := by
    rw [← total_keep,← total_keep,← total_add,← total_sub]
    apply Exterior41.total_le
    intro v
    have := degree_le k cap v
    have := degree_split G v
    by_cases b : high G v
    · by_cases h : core G v <;> simp [keep,mixed,Small35.weight,h,b]
      omega
    simp [keep,mixed,Small35.weight,b,positive k cap done v b]
  change count (high G) = 38 at hi
  omega

end Erdos151.Order67.Master.Wide38
