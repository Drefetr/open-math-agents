import order67_lean.master.HighDropSum
import order67_lean.master.MiddleRows

/-! Charge the exterior comparison on the same keys as the weighted
objective. The active multiplier only transfers bare incidences. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices

variable {G : Host}

theorem root_active_bound (k : K4Free G) (cap : Cap G) (v : V) :
    Selection.r G v ≤ (key G v).b - (key G v).t := by
  have le : Selection.r G v + highBare G v ≤ bareDegree G v :=
    count_disjoint_le (fun _ e => e.2) (fun _ e => e.1)
      (fun _ u t => Nat.not_lt_of_ge (WitnessCore.active_low k cap u.1) t.2)
  change Selection.r G v ≤ bareDegree G v - highBare G v
  omega

private theorem root_t (G : Host) (v : V) : (key G v).t = Selection.t G v := by
  apply Nat.le_antisymm
  · exact count_mono fun _ h => ⟨h.2,h.1⟩
  exact count_mono fun _ h => ⟨h.2,h.1⟩

/-- At most two further deletions are possible. The number of active
bare neighbours alone suffices to bound the allowed choices of price. -/
theorem root_floor_le {m d u v j : Nat} (hi : m ≤ 32)
    (drop : j = 0 ∨ highDrop (u+v) + 18 + 8*((j : Int)-1) ≤ m) :
    rootFloor m d u ≤ minimum12 d j := by
  have bounds : j = 0 ∨ (j = 1 ∧ u ≤ 2 ∧ (m ≤ 24 → u = 0)) ∨
      (j = 2 ∧ u = 0 ∧ 24 < m) := by
    unfold highDrop at drop
    repeat' split at drop
    all_goals omega
  unfold rootFloor
  rcases bounds with rfl | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩
  all_goals
    dsimp only
    repeat' split
    all_goals omega

private theorem root_transfer (G : Host) :
    Exterior41.total (fun v => (if (key G v).high then (Selection.r G v : Int) else 0) -
      (if (key G v).a then ((key G v).t : Int) else 0)) = 0 := by
  have eq : Exterior41.total (fun v => (if (key G v).high then (Selection.r G v : Int) else 0) -
      (if (key G v).a then ((key G v).t : Int) else 0)) =
      Exterior41.total (fun v => keep (high G v) (Selection.r G v : Int) -
        keep (active G v) (Selection.t G v : Int)) := by
    apply total_congr
    intro v
    simp only [key_high,key_active,root_t,keep,high]
    by_cases h : active G v
    · rw [if_pos ((key_active G v).mpr h),if_pos h]
      by_cases q : 6 ≤ bareDegree G v <;> simp [q]
    rw [if_neg (fun e => h ((key_active G v).mp e)),if_neg h]
    by_cases q : 6 ≤ bareDegree G v <;> simp [q]
  rw [eq,total_sub,high_bare_balance,Int.sub_self]

theorem root_nonneg (k : K4Free G) (cap : Cap G) (done : Complete G)
    (tables : ShortTables) (fl : WitnessCore.OrderFloor G 27)
    (ex : ∀ Q, Witness G Q → 18 ≤ exc Q) (top : supportSize G ≤ 37)
    {r : V → Nat} (L : Links G r)
    (fees : ∀ n, ComparisonFloors.Floor 12 n (ComparisonFloors.val Selection32.reduced12 n))
    {c : Book} (sz : highCount G = c.H) (a : RootRates)
    (hi : (a.high = 0 ∧ a.active = 0) ∨ (exc (J G) ≤ a.top ∧ a.top ≤ 32)) :
    0 ≤ Exterior41.total (fun v => rootBill c a (key G v) (degree G v) (r v) (Selection.r G v)) := by
  unfold rootBill
  rw [total_add,total_mul,total_mul,root_transfer,Int.mul_zero,Int.add_zero]
  rcases hi with zero | ⟨upper,small⟩
  · simp [zero.1]
  apply Int.mul_nonneg (by omega)
  let pay := fun v => rootFloor a.top (degree G v) (Selection.r G v)
  have bound (x : V) (_hx : high G x) : pay x ≤ Selection.width G -
      2 * neighbours G (fun v => (degree G v : Int) + bareDegree G v) x + highLink G r x := by
    obtain ⟨j,drop,price⟩ := high_price k cap tables fl ex top L fees x
    refine Int.le_trans (root_floor_le (v := Selection.a G x) (j := j) small ?_) price
    omega
  refine Int.le_trans (high_sum_pure k cap done sz r pay bound) ?_
  apply Exterior41.total_le
  intro v
  have b : (key G v).b = bareDegree G v := rfl
  have deg : degree G v - bareDegree G v = degree (marked G) v := by
    have := degree_split G v
    omega
  simp only [rootRow,linkMax,highLink,root_t,key_high,b,deg,keep,high,pay]
  by_cases q : 6 ≤ bareDegree G v <;> simp [q]

end Erdos151.Order67.Master

