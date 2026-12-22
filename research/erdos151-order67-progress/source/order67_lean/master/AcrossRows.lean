import order67_lean.master.AcrossModel
import order67_lean.master.RootBalance

/-! The contact partition and four incidence sums are charged at the
vertices. The only correction at a cut uses the active order and the
internal excess. The marked incidences at high roots are covered by
nineteen per end, debiting the shortfall at the other end. -/
namespace Erdos151.Order67.Master
open scoped Classical
open Reduction Exterior41 LowerPrices Lower33
local notation "sumV" => Exterior41.total
variable {G : Host}

private theorem across_floor_le {m d u v j : Nat} (hi : m ≤ 32)
    (drop : j = 0 ∨ highDrop (u+v) + 18 + 8*((j : Int)-1) ≤ m) :
    acrossFloor m d u ≤ minimum12 d j := by
  unfold acrossFloor
  split
  · have eq : j = 0 := by
      unfold highDrop at drop
      repeat' split at drop
      all_goals omega
    rw [eq]
  exact root_floor_le hi drop

theorem across_domain (k : K4Free G) (cap : Cap G) (v : V) :
    Selection.r G v ≤ (key G v).b - (key G v).t ∧
    Selection.a G v ≤ degree G v - (key G v).b ∧
    ((key G v).a = true → 8 ≤ Selection.a G v) := by
  refine ⟨root_active_bound k cap v,?_,?_⟩
  · have := partition_degree (marked G) (active G) v
    have := degree_split G v
    change into (marked G) (active G) v ≤ degree G v - bareDegree G v
    omega
  intro hv
  have a := (key_active G v).mp hv
  have d := minJ k v a
  change 8 ≤ degree (cut (marked G) (active G)) v at d
  rwa [inside_degree a] at d

namespace Across

private theorem t_eq (G : Host) (v : V) : (key G v).t = Selection.t G v :=
  Nat.le_antisymm (count_mono fun _ h => ⟨h.2,h.1⟩) (count_mono fun _ h => ⟨h.2,h.1⟩)

private theorem m_eq (G : Host) (v : V) :
    degree G v - (key G v).b = degree (marked G) v := by
  change degree G v - bareDegree G v = _
  have := degree_split G v
  omega

private theorem j_eq (G : Host) (v : V) :
    degree (marked G) v - Selection.a G v = Selection.j G v := by
  unfold Selection.a Selection.j
  have := partition_degree (marked G) (active G) v
  omega

private theorem degree_sum (F : Host) (S : Set67) :
    sumV (fun v => (into F S v : Int)) = sumV (fun v => keep (S v) (degree F v : Int)) := by
  simpa only [mass,keep,if_true,into,true_and,degree] using mass_symm F (fun _ => True) S

private theorem marked_credit (k : K4Free G) (cap : Cap G) :
    38 * sumV (fun v => keep (high G v) (degree (marked G) v : Int)) ≤
    2 * sumV (fun v => keep (high G v)
      (neighbours (marked G) (fun y => 13 + (bareDegree G y : Int)) v)) +
    sumV (fun v => keep (¬ high G v) (2 * (6 - (bareDegree G v : Int)) * Selection.j G v)) := by
  rw [high_swap,← degree_sum,← total_mul,← total_mul,← total_add]
  apply Exterior41.total_le
  intro v
  have le : into (marked G) (high G) v ≤ Selection.j G v := count_mono fun _ h =>
    ⟨fun a => Nat.not_lt_of_ge (WitnessCore.active_low k cap a) h.1,h.2⟩
  rw [Int.mul_comm _ (13 + (bareDegree G v : Int)),Int.add_mul]
  by_cases h : high G v
  · rw [keep,if_neg (fun no => no h)]
    have b : (6 : Int) ≤ bareDegree G v := Int.ofNat_le.mpr h
    have := Int.mul_le_mul_of_nonneg_right b
      (Int.natCast_nonneg (into (marked G) (high G) v))
    omega
  rw [keep,if_pos h,Int.mul_assoc 2 (6 - (bareDegree G v : Int))]
  have b : 0 ≤ 6 - (bareDegree G v : Int) := by unfold high at h; omega
  have mul := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr le) b
  simp only [Int.sub_mul] at mul ⊢
  omega

private theorem sum_root (k : K4Free G) (cap : Cap G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (top : supportSize G ≤ 37) {r : V → Nat} (L : Links G r)
    (fees : ∀ n, ComparisonFloors.Floor 12 n (ComparisonFloors.val Selection32.reduced12 n))
    {H : Nat} (sz : highCount G = H) (z : AcrossRates)
    (hi : exc (J G) ≤ z.top ∧ z.top ≤ 32) :
    0 ≤ sumV (fun v => acrossRoot H z.top (key G v) (degree G v) (r v)
      (Selection.r G v) (Selection.a G v)) := by
  let pen := fun v => acrossFloor z.top (degree G v) (Selection.r G v + Selection.a G v)
  have bound (v : V) (_ : high G v) : pen v ≤ Selection.width G -
      2 * neighbours G (fun y => (degree G y : Int) + bareDegree G y) v + highLink G r v := by
    obtain ⟨j,drop,price⟩ := high_price k cap tables fl ex top L fees v
    refine Int.le_trans (across_floor_le (v := 0) (j := j) hi.2 ?_) price
    rw [Nat.add_zero]
    omega
  have old := high_sum k cap sz r pen bound
  have credit := marked_credit k cap
  have point (v : V) :
      acrossRoot H z.top (key G v) (degree G v) (r v) (Selection.r G v) (Selection.a G v) +
        38 * keep (high G v) (degree (marked G) v : Int) =
      (((H : Int) - 2 * (Selection.t G v : Int)) * ((degree G v : Int) + bareDegree G v) +
        2 * (13 - (degree G v : Int)) * Selection.j G v +
        keep (high G v) (highLink G r v - pen v -
          2 * neighbours (marked G) (fun y => 13 + (bareDegree G y : Int)) v)) +
        2 * keep (high G v) (neighbours (marked G) (fun y => 13 + (bareDegree G y : Int)) v) +
        keep (¬ high G v) (2 * (6 - (bareDegree G v : Int)) * Selection.j G v) := by
    simp only [acrossRoot,m_eq,j_eq,t_eq,key_high,keep]
    have b : (key G v).b = bareDegree G v := rfl
    rw [b]
    by_cases h : 6 ≤ bareDegree G v <;> simp only [high,h,if_true,if_false,not_true_eq_false,not_false_eq_true,
      linkMax,highLink,pen] <;> omega
  have eq := total_congr point
  rw [total_add,total_mul,total_add,total_add,total_mul] at eq
  dsimp only [highSum] at old
  omega

end Across

open Across in
theorem across_bound (k : K4Free G) (cap : Cap G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (top : supportSize G ≤ 37) {r : V → Nat} (L : Links G r)
    (fees : ∀ n, ComparisonFloors.Floor 12 n (ComparisonFloors.val Selection32.reduced12 n))
    {c : Book} (sz : highCount G = c.H) (z : AcrossRates)
    (lo : 67 ≤ z.lim + c.H + supportSize G)
    (hi : exc (J G) ≤ z.top ∧ z.top ≤ 32) :
    acrossCost z c.H (supportSize G) (exc (J G)) ≤
      sumV (fun v => acrossBill c z (key G v) (degree G v) (r v)
        (Selection.r G v) (Selection.a G v)) := by
  have n := inactive_count k cap
  have eq : 67 - (c.H : Int) - supportSize G = count (Selection.inactive G) := by omega
  have head := Int.mul_nonneg (Int.natCast_nonneg z.hi) (sum_root k cap tables fl ex top L fees sz z hi)
  have cont := Int.mul_le_mul_of_nonneg_left
    (Int.le_of_sub_nonneg (Across.nonneg k cap (lim := z.lim) (by omega))) (Int.natCast_nonneg z.ai2)
  have xr : sumV (fun v => (Selection.r G v : Int)) =
      sumV (fun v => keep (active G v) (bareDegree G v : Int)) := degree_sum (Selection.bareNet G) _
  have xs : sumV (fun v => (Selection.a G v : Int)) =
      sumV (fun v => keep (active G v) (degree (marked G) v : Int)) := degree_sum (marked G) _
  have xa : sumV (fun v => keep (active G v) ((Selection.a G v : Int) - 8)) = exc (J G) := by
    rw [internal_eq k]
    apply total_congr
    intro v
    by_cases a : active G v
    · have hit : degree (J G) v = Selection.a G v := inside_degree a
      rw [hit]
    simp [keep,a]
  have b (v) : (key G v).b = bareDegree G v := rfl
  have act (v) : (key G v).a = decide (active G v) := rfl
  have hid : sumV (fun v => if (key G v).high then (Selection.r G v : Int) else 0) =
      sumV (fun v => keep (high G v) (Selection.r G v : Int)) := by
    apply total_congr
    intro v
    by_cases h : 6 ≤ bareDegree G v <;> simp [keep,key_high,high,h]
  simp only [acrossBill,m_eq,j_eq]
  simp only [total_add,total_mul,total_sub,t_eq,b,act,decide_eq_true_eq]
  unfold keep at xr xs
  rw [xr,xs]
  have ht := high_bare_balance G
  rw [hid,← ht]
  unfold keep
  unfold keep at xa
  rw [xa,acrossCost,eq]
  simp only [Int.sub_self,Int.mul_zero,Int.mul_assoc] at cont ⊢
  rw [Int.mul_left_comm (z.ai2 : Int) 4] at cont
  omega

end Erdos151.Order67.Master
