import order67_lean.selection32.Cases

/-! Exact graph accounting for assigning a retained case. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41 Lower33

def fives (G : Host) : Set67 := fun x => active G x ∧ bareDegree G x = 5

noncomputable def deficit (G : Host) : Int :=
  total fun x => keep (active G x) (5 - (bareDegree G x : Int))

noncomputable def crossings (G : Host) : Int :=
  mass (marked G) (active G) (complement (active G))

variable {G : Host} {x : V}

/-- J is the inherited marked restriction. The crossing term uses the same labels. -/
theorem active_split (hx : active G x) :
    degree (J G) x + into (marked G) (complement (active G)) x + bareDegree G x =
      degree G x := by
  change degree (cut (marked G) (active G)) x + _ + _ = _
  rw [inside_degree hx, partition_degree, degree_split]

theorem five_degrees (h4 : K4Free G) (cap : Cap G) (hx : fives G x) :
    degree G x = 13 ∧ degree (marked G) x = 8 ∧ degree (J G) x = 8 ∧
      into (marked G) (complement (active G)) x = 0 := by
  have := active_split hx.1
  have := degree_split G x
  have := degree_le h4 cap x
  have := minJ h4 x hx.1
  have := hx.2
  omega

theorem five_crossing_free (h4 : K4Free G) (cap : Cap G) (hx : fives G x)
    {y : V} (e : (marked G).adj x y) : active G y := by
  apply Classical.byContradiction
  intro hy
  have le : count (fun v => v = y) ≤ into (marked G) (complement (active G)) x :=
    count_mono (fun _ eq => eq.symm ▸ ⟨hy, e⟩)
  rw [count_singleton, (five_degrees h4 cap hx).2.2.2] at le
  omega

/-- Summing ambient marked degrees on A gives full excess E.
The internal excess e counts only the edges of J. -/
theorem full_active_excess (h4 : K4Free G) :
    total (fun v => keep (active G v) ((degree (marked G) v : Int) - 8)) =
      exc (J G) + crossings G := by
  unfold exc crossings mass
  rw [orderJ h4, ← sum_degree]
  unfold supportSize
  rw [← indicator, ← total_mul, ← total_sub, ← total_add]
  apply total_congr
  intro v
  by_cases h : active G v
  · have := active_split h
    have := degree_split G v
    simp only [keep, h, if_true]
    omega
  · have off : degree (J G) v = 0 := count_empty (fun _ e => h e.2.1)
    simp [keep, h, off]

/-- D − e = m + the sum of active degree deficits. In particular the full
active excess is e + m, with each boundary edge counted just at its active end. -/
theorem deficit_balance (h4 : K4Free G) :
    deficit G - exc (J G) = crossings G + shortfall G (active G) := by
  unfold deficit exc crossings shortfall mass
  rw [orderJ h4, ← sum_degree]
  unfold supportSize
  rw [← indicator, ← total_mul, ← total_sub, ← total_sub, ← total_add]
  apply total_congr
  intro v
  by_cases h : active G v
  · have := active_split h
    simp only [keep, h, if_true]
    omega
  · have off : degree (J G) v = 0 := count_empty (fun _ e => h e.2.1)
    simp [keep, h, off]

theorem crossing_bounds (h4 : K4Free G) (cap : Cap G) :
    0 ≤ crossings G ∧ crossings G ≤ deficit G - exc (J G) := by
  constructor
  · apply Int.le_trans (Int.le_of_eq total_zero.symm)
    unfold crossings mass
    apply total_le
    intro x
    unfold keep
    split <;> omega
  · rw [deficit_balance h4]
    have := short_nonneg h4 cap (active G)
    omega

/-- Each active outside R contributes at least one and at most five to D. -/
theorem deficit_cost (h4 : K4Free G) (cap : Cap G) :
    (supportSize G : Int) - count (fives G) ≤ deficit G ∧
    deficit G ≤ 5 * ((supportSize G : Int) - count (fives G)) := by
  unfold deficit supportSize
  rw [← indicator, ← indicator, ← total_sub, ← total_mul]
  constructor <;> apply total_le <;> intro v <;> by_cases h : active G v
  all_goals
    first
    | have low := WitnessCore.active_low h4 cap h
      simp only [fives, keep, h, true_and, if_true]
      split <;> omega
    | simp [fives, keep, h]

/-- Natural costs for the checker, with signed differences preserved until
nonnegativity has been proved. -/
theorem natural_cost (h4 : K4Free G) (cap : Cap G)
    (lo : 0 ≤ exc (J G)) (bound : deficit G - exc (J G) ≤ 7) :
    let e := (exc (J G)).toNat
    let d := (deficit G).toNat
    let m := (crossings G).toNat
    let p := count (fives G)
    let t := supportSize G
    e ≤ d ∧ m ≤ d - e ∧ d ≤ e + 7 ∧ p ≤ t ∧ t - p ≤ d ∧ d ≤ 5 * (t - p) := by
  have := crossing_bounds h4 cap
  have := deficit_cost h4 cap
  have sub : count (fives G) ≤ supportSize G := count_mono (fun _ h => h.1)
  dsimp
  omega

/-- This is conditional on the order, rank, density, upper, spanning and
boundary results for the same H32 host. The parity cut uses the internal e. -/
theorem graph_domain (h4 : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (h32 : highCount G = 32) (floor27 : WitnessCore.OrderFloor G 27)
    (rank : RankBound G) (density : (supportSize G : Int) < 2 * exc (J G))
    (upper : exc (J G) ≤ 20) (span : ∀ Q, Witness G Q → order Q = supportSize G)
    (five : 1 ≤ count (fives G)) (bound : deficit G - exc (J G) ≤ 7) :
    Domain (exc (J G)).toNat (supportSize G) (deficit G).toNat (count (fives G)) := by
  have lo := atLeast18 h4 bad floor27 rank density
  have even : exc (J G) = 2 * edges (J G) - 8 * (order (J G) : Int) := by
    unfold exc
    rw [twice_edges]
  obtain ⟨Q, w⟩ := noncolourable_iff_witness.mp bad
  have tw := span Q w
  have low : 27 ≤ order Q := floor27 Q w
  have hi := (WitnessCore.order_bounds h4 cap w).2
  obtain ⟨de, _, dh, sub, a, b⟩ := natural_cost h4 cap (by omega) bound
  apply domain_iff.mpr
  refine ⟨by omega, by omega, by omega, ?_, de, dh, five, sub, a, b⟩
  intro e18
  exact skipMiddle h4 bad rank (by omega) span

theorem assignCase (h4 : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (h32 : highCount G = 32) (floor27 : WitnessCore.OrderFloor G 27)
    (rank : RankBound G) (density : (supportSize G : Int) < 2 * exc (J G))
    (upper : exc (J G) ≤ 20) (span : ∀ Q, Witness G Q → order Q = supportSize G)
    (five : 1 ≤ count (fives G)) (bound : deficit G - exc (J G) ≤ 7) :
    ∃ c ∈ rows, exc (J G) = (c.e : Int) ∧
      c.Fits (exc (J G)).toNat (supportSize G) (count (fives G)) := by
  obtain ⟨c, hc, fits⟩ :=
    domain_cover (graph_domain h4 cap bad h32 floor27 rank density upper span five bound)
  have := atLeast18 h4 bad floor27 rank density
  have := fits.1
  exact ⟨c, hc, by omega, fits⟩

end Erdos151.Order67.Selection32
