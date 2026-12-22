import order67_lean.lower33.Lower33

/-! Main graph quantities used by the lower prices. All labels are ambient.
The crossing correction scans each marked edge from its active end only. -/
namespace Erdos151.Order67.LowerPrices
open Reduction Exterior41
open scoped Classical

variable {G : Host}

noncomputable def full (G : Host) : Int :=
  Exterior41.total fun v => keep (active G v) ((degree (marked G) v : Int) - 8)

noncomputable def crossingAt (G : Host) (v : V) : Nat :=
  count (fun y => (marked G).adj v y ∧ ¬ active G y)

noncomputable def crossing (G : Host) : Int :=
  Exterior41.total fun v => keep (active G v) (crossingAt G v : Int)

theorem crossingAt_eq (G : Host) (v : V) :
    crossingAt G v = into (marked G) (complement (active G)) v :=
  Nat.le_antisymm (count_mono fun _ h => ⟨h.2,h.1⟩)
    (count_mono fun _ h => ⟨h.2,h.1⟩)

theorem crossing_eq (G : Host) :
    crossing G = mass (marked G) (active G) (complement (active G)) :=
  total_congr fun v => by rw [crossingAt_eq]

theorem crossing_nonneg (G : Host) : 0 ≤ crossing G := by
  rw [← total_zero]
  apply Exterior41.total_le
  intro v
  unfold keep
  split <;> omega

theorem split_active {v : V} (hv : active G v) :
    degree (Lower33.J G) v + crossingAt G v = degree (marked G) v := by
  change degree (cut (marked G) (active G)) v + _ = _
  rw [inside_degree hv,crossingAt_eq,partition_degree]

/-- The slack in the row inside at an active vertex is its *internal* excess. -/
theorem cross_le (k : K4Free G) {v : V} (hv : active G v) :
    crossingAt G v + 8 ≤ degree (marked G) v := by
  have := split_active hv
  have := Lower33.minJ k v hv
  omega

theorem internal_eq (k : K4Free G) :
    Lower33.exc (Lower33.J G) = Exterior41.total
      (fun v => keep (active G v) ((degree (Lower33.J G) v : Int) - 8)) := by
  unfold Lower33.exc
  rw [Lower33.orderJ k,← sum_degree,supportSize,← indicator,← total_mul,← total_sub]
  apply total_congr
  intro v
  by_cases h : active G v
  · simp [keep,h]
  · have z : degree (Lower33.J G) v = 0 := count_empty fun _ e => h e.2.1
    simp [keep,h,z]

theorem crossing_identity (k : K4Free G) :
    full G = Lower33.exc (Lower33.J G) + crossing G := by
  rw [internal_eq k]
  unfold full crossing
  rw [← total_add]
  apply total_congr
  intro v
  by_cases h : active G v
  · have := split_active h
    simp only [keep,h,if_true]
    omega
  · simp [keep,h]

theorem internal_even (G : Host) : Lower33.exc (Lower33.J G) % 2 = 0 := by
  unfold Lower33.exc
  rw [twice_edges]
  omega

theorem internal_nonneg (k : K4Free G) : 0 ≤ Lower33.exc (Lower33.J G) := by
  rw [internal_eq k,← total_zero]
  apply Exterior41.total_le
  intro v
  by_cases h : active G v
  · have := Lower33.minJ k v h
    simp only [keep,h,if_true]
    omega
  · simp [keep,h]

private theorem cast_total (f : V → Nat) :
    (Reduction.total f : Int) = Exterior41.total (fun v => (f v : Int)) := by
  unfold Reduction.total Exterior41.total
  induction List.finRange 67 with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem induced_eq (k : K4Free G) : inducedExcess G = Lower33.exc (Lower33.J G) := by
  unfold inducedExcess Lower33.exc
  rw [Lower33.orderJ k,← sum_degree,cast_total]
  refine congrArg (fun z => z - 8 * (supportSize G : Int)) (total_congr ?_)
  intro v
  by_cases h : active G v
  · change _ = (degree (cut (marked G) (active G)) v : Int)
    rw [if_pos h,inside_degree h]
    rfl
  · have z : degree (Lower33.J G) v = 0 := count_empty fun _ e => h e.2.1
    rw [if_neg h,z]

theorem debt_eq (G : Host) : Reduction.debt G =
    Exterior41.total (fun v => keep (active G v) (5 - (bareDegree G v : Int))) := by
  unfold Reduction.debt supportSize
  rw [cast_total,← indicator,← total_mul,← total_sub]
  apply total_congr
  intro v
  by_cases h : active G v <;> simp [keep,h]

theorem debt_identity (G : Host) :
    Reduction.debt G = full G + shortfall G (active G) := by
  rw [debt_eq]
  unfold full shortfall
  rw [← total_add]
  apply total_congr
  intro v
  have := degree_split G v
  by_cases h : active G v <;> simp only [keep,h,if_true,if_false] <;> omega

theorem full_le_debt (k : K4Free G) (cap : Cap G) : full G ≤ Reduction.debt G := by
  rw [debt_identity]
  have := short_nonneg k cap (active G)
  omega

theorem internal_le_debt (k : K4Free G) (cap : Cap G) :
    Lower33.exc (Lower33.J G) ≤ Reduction.debt G := by
  have := crossing_identity k
  have := crossing_nonneg G
  have := full_le_debt k cap
  omega

theorem debt_upper (G : Host) : Reduction.debt G ≤ 5 * (supportSize G : Int) := by
  unfold Reduction.debt
  omega

theorem support_bound (k : K4Free G) (cap : Cap G) :
    highCount G + supportSize G ≤ 67 := by
  rw [Nat.add_comm]
  exact WitnessCore.supportSize_add_highCount_of (WitnessCore.lowSupport k cap)

noncomputable def activeFive (G : Host) : Nat :=
  count fun v => active G v ∧ bareDegree G v = 5

theorem debt_five (G : Host) :
    Reduction.debt G ≤ 5 * ((supportSize G : Int) - activeFive G) := by
  rw [debt_eq,supportSize,activeFive,← indicator,← indicator,← total_sub,← total_mul]
  apply Exterior41.total_le
  intro v
  by_cases h : active G v <;> by_cases b : bareDegree G v = 5 <;> simp [keep,h,b] <;> omega

/-- The input domain before the prefix maxima of LiveDeletion.cpp, with
the default U = 41 and j = 0. No loss estimate is used to obtain this. -/
theorem initial (k : K4Free G) (cap : Cap G) (hh : 26 ≤ highCount G)
    (lo : 21 ≤ supportSize G)
    (den : 14 * (supportSize G : Int) ≤ 48 * Lower33.exc (Lower33.J G))
    (top : full G < 103) :
    supportSize G ≤ 41 ∧
    8 ≤ Lower33.exc (Lower33.J G) ∧ Lower33.exc (Lower33.J G) ≤ 102 ∧
    Lower33.exc (Lower33.J G) % 2 = 0 ∧
    Lower33.exc (Lower33.J G) ≤ Reduction.debt G ∧
    Reduction.debt G ≤ 5 * (supportSize G : Int) ∧
    Lower33.exc (Lower33.J G) ≤ 5 * 41 ∧
    2 * (supportSize G : Int) ≤ 10 * 41 + Lower33.exc (Lower33.J G) := by
  have := support_bound k cap
  have := crossing_identity k
  have := crossing_nonneg G
  have := internal_even G
  have := internal_le_debt k cap
  have := debt_upper G
  omega

end Erdos151.Order67.LowerPrices
