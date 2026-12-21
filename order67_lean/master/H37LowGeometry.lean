import order67_lean.master.Five36Geometry
import order67_lean.master.H37LowMass

/-! The only exposed vertex has marked degree between five and
seven. Every other low has marked degree at least eight. -/
namespace Erdos151.Order67.Master.H37Low
open Reduction Exterior41 LowerPrices Lower33
open Small35 (low debit lows Pure stay missingDegree missingBare)
open Five36 (Prices Row At)
open scoped Classical
variable {G : Host} {z : Int} {top : Nat}

structure Data (G : Host) (z : Int) (top : Nat) : Prop where
  hi : Reduction.highCount G = 37
  size : supportSize G = 29
  few : crossing G ≤ 7
  inactive : ∀ x, Selection.inactive G x → (degree (marked G) x : Int) = crossing G
  marks : 232+z+(crossing G-5) ≤ Exterior41.total (fun x => keep (active G x) (degree (marked G) x : Int))
  level : exc (J G) ≤ top+4 ∨ 26 ≤ top
  pure : Pure G
  on : ∀ x, Reduction.bareDegree G x + 8 ≤ degree G x → active G x ∨ 8 ≤ crossing G
  positive : ∀ x, ¬ high G x → Reduction.bareDegree G x + 5 ≤ degree G x
  light : Exterior41.total (fun y => keep (lows G y) (Small35.weight G y)) ≤ 510
  width : Selection.width G ≤ 1480

theorem geometry (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 37) (sz : supportSize G = 29)
    (ex : exc (J G) ≤ top+4 ∨ 26 ≤ top) (extra : 22 ≤ exc (J G))
    (five : 5 ≤ crossing G) (few : crossing G ≤ 7) (lo : z ≤ exc (J G)+5) :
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
  have light : Exterior41.total (fun y => keep (lows G y) (Small35.weight G y)) ≤ 510 := by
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
  refine ⟨h,sz,few,inactive,?_,ex,pure,?_,?_,light,?_⟩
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



end Erdos151.Order67.Master.H37Low
