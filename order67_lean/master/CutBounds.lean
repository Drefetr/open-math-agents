import order67_lean.master.Mixed34

/-! Small marked cuts constrain both the active order and the total
pure excess. The same bounds apply at every reduced high count. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

/-- Count mixed vertices on the exterior, allowing both highs and lows. -/
def exposed (G : Host) (x : V) : Prop := ¬ active G x ∧ support (marked G) x

theorem exterior_mass (k : K4Free G) (stop : NoSigning G) (few : crossing G ≤ 7) :
    5 * (count (exposed G) : Int) ≤ crossing G ∧
    (count (exposed G) = 0 ↔ crossing G = 0) := by
  have bound : 5 * (count (exposed G) : Int) ≤ crossing G := by
    rw [← marked_exterior k stop few,← indicator,← total_mul]
    apply Exterior41.total_le
    intro v
    by_cases h : exposed G v
    · have p := WitnessCore.support_iff_degree_pos.mp h.2
      have big : 5 ≤ degree (marked G) v := by
        apply Classical.byContradiction
        intro small
        have := heavy_pure k stop (show degree (marked G) v ≤ 4 by omega)
        have := degree_split G v
        omega
      simp only [keep,if_pos h,if_pos h.1]
      omega
    rw [keep,if_neg h]
    unfold keep
    split <;> omega
  refine ⟨bound,?_,fun _ => by omega⟩
  intro none
  rw [← marked_exterior k stop few,← total_zero]
  apply total_congr
  intro v
  by_cases a : active G v
  · simp [keep,a]
  have no : ¬ support (marked G) v := by
    intro h
    have le : count (fun w => w = v) ≤ count (exposed G) :=
      count_mono fun _ e => e.symm ▸ (show exposed G v from ⟨a,h⟩)
    rw [count_singleton] at le
    omega
  have d := mt WitnessCore.support_iff_degree_pos.mpr no
  simp [keep,a,show degree (marked G) v = 0 by omega]

theorem inactive_exposed (k : K4Free G) (cap : Cap G) (done : Complete G) :
    count (Selection.inactive G) ≤ count (exposed G) := by
  apply count_mono
  intro v a
  refine ⟨a.1,WitnessCore.support_iff_degree_pos.mpr ?_⟩
  have := degree_ge k cap done v
  have := degree_split G v
  have h : ¬ 6 ≤ Reduction.bareDegree G v := a.2
  omega

theorem small_cut_bounds (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (done : Complete G) (few : crossing G ≤ 7) :
    (crossing G = 0 ∧ supportSize G + Reduction.highCount G = 67) ∨
    (5 ≤ crossing G ∧ count (exposed G) = 1 ∧
      66 ≤ supportSize G + Reduction.highCount G) := by
  obtain ⟨limit,zero⟩ := exterior_mass k stop few
  have := inactive_exposed k cap done
  have := Across.inactive_count k cap
  have := crossing_nonneg G
  omega

/-- This inequality uses the actual number of mixed vertices. Each
pure exterior degree is bounded by nine plus its contribution to X. -/
theorem pure_mass (k : K4Free G) (cap : Cap G) :
    twice G + shortfall G (active G) ≤ 603 + 4 * (supportSize G : Int) +
      4 * (count (exposed G) : Int) + (pureX G : Int) := by
  have base : Exterior41.total (fun _ => 9) = 603 := by decide +kernel
  have cast (f : V → Nat) : (Reduction.total f : Int) =
      Exterior41.total (fun v => (f v : Int)) := by
    unfold Reduction.total Exterior41.total
    induction List.finRange 67 with
    | nil => rfl
    | cons x xs ih => simp [ih]
  unfold supportSize pureX shortfall
  rw [← sum_degree,← base,← indicator,← indicator,cast]
  simp only [← total_mul,← total_add]
  apply Exterior41.total_le
  intro v
  have := degree_le k cap v
  have d := degree_split G v
  by_cases a : active G v
  · have miss : ¬ exposed G v := fun e => e.1 a
    simp only [keep,if_pos a,if_neg miss]
    omega
  by_cases h : support (marked G) v
  · have hit : exposed G v := ⟨a,h⟩
    simp only [keep,if_neg a,if_pos hit,if_pos h]
    omega
  have z := mt WitnessCore.support_iff_degree_pos.mpr h
  have miss : ¬ exposed G v := fun e => h e.2
  simp only [keep,if_neg a,if_neg miss,if_neg h]
  omega

theorem pure_floor33 (k : K4Free G) (cap : Cap G) (stop : NoSigning G) (p : Pure33 G)
    (tight : exc (J G) = 18) (large : 413 ≤ edges G) : 69 + debt G ≤ (pureX G : Int) := by
  have := p.size
  have := p.noCross
  have z := (exterior_mass k stop (by omega)).2.mpr p.noCross
  have := pure_mass k cap
  have := crossing_identity k
  have := debt_identity G
  have := twice_edges G
  omega

end Erdos151.Order67.Master
