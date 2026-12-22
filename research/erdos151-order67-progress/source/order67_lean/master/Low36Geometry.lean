import order67_lean.master.Five36Geometry
import order67_lean.master.Low36Mass

/-! The only exposed vertex has marked degree between five and
seven. Every other low has marked degree at least eight. -/
namespace Erdos151.Order67.Master.Low36
open Reduction Exterior41 LowerPrices Lower33
open Small35 (low debit lows Pure stay missingDegree missingBare)
open Five36 (Prices Row At)
open scoped Classical
variable {G : Host} {z : Int} {top : Nat}

structure Data (G : Host) (z : Int) (top : Nat) : Prop where
  hi : Reduction.highCount G = 36
  size : supportSize G = 30
  marks : 240+z+(if 8 ≤ crossing G then 1 else 0) ≤ Exterior41.total (fun x => keep (active G x) (degree (marked G) x : Int))
  level : exc (J G) ≤ top ∨ 34 ≤ top
  pure : Pure G
  on : ∀ x, Reduction.bareDegree G x + 8 ≤ degree G x → active G x ∨ 8 ≤ crossing G
  positive : ∀ x, ¬ high G x → Reduction.bareDegree G x + 5 ≤ degree G x
  light : Exterior41.total (fun y => keep (lows G y) (Small35.weight G y)) ≤ 528
  width : Selection.width G ≤ 1472

theorem geometry (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 36) (sz : supportSize G = 30)
    (ex : exc (J G) ≤ top ∨ 34 ≤ top) (extra : 22 ≤ exc (J G))
    (five : 5 ≤ crossing G) (few : crossing G ≤ 7) (lo : z ≤ exc (J G)+crossing G) :
    Data G z top := by
  have k := f.free
  have cap := f.cap
  have card : count (Selection.inactive G) = 1 := by
    have := Across.inactive_count k cap
    omega
  have pure (v) (y : high G v) : degree G v = Reduction.bareDegree G v := by
    apply Classical.byContradiction
    intro bad
    have hit : exposed G v := by
      refine ⟨fun a => Nat.not_lt_of_ge (WitnessCore.active_low k cap a) y,
        WitnessCore.support_iff_degree_pos.mpr ?_⟩
      have := degree_split G v
      omega
    have extra : count (Selection.inactive G) + count (fun u => u = v) ≤ count (exposed G) := by
      refine count_disjoint_le ?_ (fun _ e => e.symm ▸ hit) (fun _ i e => i.2 (e.symm ▸ y))
      intro u i
      have a : ¬ 6 ≤ Reduction.bareDegree G u := i.2
      have := degree_ge k cap done u
      have := degree_split G u
      exact ⟨i.1,WitnessCore.support_iff_degree_pos.mpr (by omega)⟩
    rw [count_singleton] at extra
    have := (exterior_mass k stop few).1
    omega
  have d : exc (J G) + crossing G ≤ debt G := by
    rw [← crossing_identity k]
    exact full_le_debt k cap
  have lost : debt G ≤ Exterior41.total (missingBare G) := by
    rw [debt_eq]
    apply total_le
    intro v
    by_cases a : active G v
    · have lo : ¬ high G v := fun y => Nat.not_lt_of_ge (WitnessCore.active_low k cap a) y
      simp [missingBare,keep,a,lo]
    simp only [missingBare,keep,if_neg a]
    unfold high
    split <;> omega
  have dropped : 8-crossing G ≤ Exterior41.total (missingDegree G) := by
    have bound : Exterior41.total (fun u => keep (Selection.inactive G u) (8-crossing G)) ≤
        Exterior41.total (missingDegree G) := by
      apply total_le
      intro v
      have := degree_le k cap v
      by_cases a : Selection.inactive G v
      · have b : ¬ 6 ≤ Reduction.bareDegree G v := a.2
        have cnt : Exterior41.total (fun u => keep (u = v) (degree (marked G) v : Int)) ≤
            Exterior41.total (fun u => keep (¬ active G u) (degree (marked G) u : Int)) := by
          apply total_le
          intro u
          by_cases e : u = v
          · subst u
            simp [keep,a.1]
          simp only [keep,if_neg e]
          split <;> omega
        rw [total_keep,count_singleton,marked_exterior k stop few] at cnt
        have := degree_split G v
        simp only [missingDegree,keep,if_pos a,if_pos (show ¬ high G v from b)]
        omega
      simp only [missingDegree,keep,if_neg a]
      split <;> omega
    rw [total_keep,card] at bound
    omega
  have light : Exterior41.total (fun y => keep (lows G y) (Small35.weight G y)) ≤ 528 := by
    have sum : Exterior41.total (fun y => keep (lows G y) (Small35.weight G y)) +
        Exterior41.total (missingBare G) + Exterior41.total (missingDegree G) =
        (count (lows G) : Int) * 18 := by
      rw [← total_add,← total_add,← total_keep]
      apply total_congr
      intro v
      unfold lows Small35.weight missingBare missingDegree keep
      split <;> omega
    rw [size h] at sum
    omega
  have inactive (x) (a : Selection.inactive G x) : (degree (marked G) x : Int) = crossing G := by
    have unique (y) (b : Selection.inactive G y) : y = x := by
      apply Classical.byContradiction
      intro no
      have e : count (fun i => i = y) + count (fun i => i = x) ≤ count (Selection.inactive G) :=
        count_disjoint_le (fun _ h => h.symm ▸ b) (fun _ h => h.symm ▸ a)
          (fun _ hy hx => no (hy.symm.trans hx))
      rw [count_singleton,count_singleton] at e
      omega
    have eq : Exterior41.total (fun y => keep (¬ active G y) (degree (marked G) y : Int)) =
        Exterior41.total (fun y => keep (y = x) (degree (marked G) x : Int)) := by
      apply total_congr
      intro y
      by_cases e : y = x
      · subst y
        simp [keep,a.1]
      by_cases hy : active G y
      · simp [keep,e,hy]
      have hv : high G y := Classical.byContradiction fun nh => e (unique y ⟨hy,nh⟩)
      have := pure y hv
      have := degree_split G y
      simp only [keep,if_neg e]
      omega
    rw [total_keep,count_singleton,marked_exterior k stop few] at eq
    omega
  have marked_count := marked_cut_size k stop few
  refine ⟨h,sz,?_,ex,pure,?_,?_,light,?_⟩
  · have eq : Exterior41.total (fun x => keep (active G x) (degree (marked G) x : Int)) =
        twice (marked G) - crossing G := by
      rw [← marked_exterior k stop few,← sum_degree,← total_sub]
      apply total_congr
      intro v
      by_cases a : active G v <;> simp [keep,a]
    omega
  · intro x
    have := degree_split G x
    intro full
    left
    apply Classical.byContradiction
    intro off
    by_cases y : high G x
    · have := pure x y
      omega
    have := inactive x ⟨off,y⟩
    omega
  · intro x y
    have := degree_split G x
    by_cases on : active G x
    · have := minJ k x on
      have := degree_mono (show Sub (J G) (marked G) from fun _ _ e => e.1) x
      omega
    have := inactive x ⟨on,y⟩
    omega
  have := ambient_width G
  have := twice_edges G
  have flat : Exterior41.total (fun _ => 13) = 871 := by decide +kernel
  have upper : twice G ≤ 871 := by
    rw [← sum_degree,← flat]
    exact Exterior41.total_le fun v => Int.ofNat_le.mpr (degree_le k cap v)
  omega



set_option maxHeartbeats 800000
/-- If all highs are pure, a crossing of at least eight supplies
one extra unit at the inactive low, even if it has marked degree eight. -/
theorem many_geometry (f : Facts G) (h : Reduction.highCount G = 36) (sz : supportSize G = 30)
    (ex : exc (J G) ≤ top) (extra : 22 ≤ exc (J G))
    (pure : Pure G) (many : 8 ≤ crossing G) (lo : z+1 ≤ exc (J G)+crossing G) :
    Data G z top := by
  have k := f.free
  have cap := f.cap
  have card : count (Selection.inactive G) = 1 := by
    have := Across.inactive_count k cap
    omega
  have active_total : Exterior41.total (fun x => keep (active G x) (degree (marked G) x : Int)) =
      8*(supportSize G : Int) + full G := by
    unfold full supportSize
    rw [← indicator,← total_mul,← total_add]
    apply total_congr
    intro x
    unfold keep
    split <;> omega
  have beyond : crossing G ≤ Exterior41.total
      (fun x => keep (Selection.inactive G x) (degree (marked G) x : Int)) := by
    rw [crossing_eq,mass_symm]
    apply Exterior41.total_le
    intro x
    have le : into (marked G) (active G) x ≤ degree (marked G) x := count_mono fun _ e => e.2
    by_cases y : high G x
    · have := pure x y
      have := degree_split G x
      unfold keep
      split <;> split <;> omega
    by_cases act : active G x <;> simp [complement,Selection.inactive,keep,act,y,le]
  have mx (x) (a : Selection.inactive G x) : 8 ≤ degree (marked G) x := by
    have uniq (y) (b : Selection.inactive G y) : y = x := by
      apply Classical.byContradiction
      intro no
      have e : count (fun i => i = y) + count (fun i => i = x) ≤ count (Selection.inactive G) :=
        count_disjoint_le (fun _ h => h.symm ▸ b) (fun _ h => h.symm ▸ a)
          (fun _ hy hx => no (hy.symm.trans hx))
      rw [count_singleton,count_singleton] at e
      omega
    have eq : Exterior41.total (fun y => keep (Selection.inactive G y) (degree (marked G) y : Int)) =
        Exterior41.total (fun y => keep (Selection.inactive G y) (degree (marked G) x : Int)) := by
      apply total_congr
      intro y
      by_cases b : Selection.inactive G y
      · rw [uniq y b]
      simp [keep,b]
    rw [eq,total_keep,card] at beyond
    omega
  have id := crossing_identity k
  have allMarks : 8*(supportSize G : Int) + full G + crossing G ≤ twice (marked G) := by
    rw [← active_total,← sum_degree]
    refine Int.le_trans (Int.add_le_add_left beyond _) ?_
    rw [← total_add]
    apply Exterior41.total_le
    intro v
    by_cases act : active G v <;> by_cases y : high G v <;> simp [Selection.inactive,keep,act,y]
  refine ⟨h,sz,by omega,.inl ex,pure,fun _ _ => .inr many,?_,?_,?_⟩
  · intro x low
    have := degree_split G x
    by_cases a : active G x
    · have := cross_le k a
      omega
    have := mx x ⟨a,low⟩
    omega
  · have upper : Exterior41.total (fun y => keep (lows G y) (Small35.weight G y)) +
        twice (marked G) ≤ (count (lows G):Int) * 26 := by
      rw [← sum_degree,← total_add,← total_keep]
      apply Exterior41.total_le
      intro v
      have := degree_le k cap v
      have := degree_split G v
      unfold Small35.weight lows keep
      by_cases y : high G v
      · have := pure v y
        simp only [y,not_true_eq_false,if_false]
        omega
      simp only [y,not_false_eq_true,if_true]
      omega
    rw [size h] at upper
    omega
  have := ambient_width G
  have := twice_edges G
  have flat : Exterior41.total (fun _ => 13) = 871 := by decide +kernel
  have upper : twice G ≤ 871 := by
    rw [← sum_degree,← flat]
    exact Exterior41.total_le fun v => Int.ofNat_le.mpr (degree_le k cap v)
  omega

end Erdos151.Order67.Master.Low36
