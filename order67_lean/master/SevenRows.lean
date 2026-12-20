import order67_lean.master.SevenDrop
import order67_lean.master.BareRows

/-! Sum the increment of active debt over the high roots by
transposing the incidence matrix of their neighbourhoods. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
local notation "sumV" => Exterior41.total
variable {G : Host} {r : V → Nat} {c : Book} {a : AcrossRates}

namespace Across
open private t_eq m_eq j_eq degree_sum marked_credit from order67_lean.master.AcrossRows

private theorem seven_swap (k : K4Free G) (cap : Cap G) :
    sumV (fun x => keep (high G x) (neighbours G (fun v => (Selection.r G v : Int)) x)) ≤
      sumV (fun v => ((Selection.t G v : Int) + Selection.j G v) * Selection.r G v) := by
  rw [high_swap]
  apply Exterior41.total_le
  intro v
  have le : into G (high G) v ≤ Selection.t G v + Selection.j G v := by
    apply count_cover_le
    intro y h
    by_cases c : Common G v y
    · exact .inr ⟨fun a => Nat.not_lt_of_ge (WitnessCore.active_low k cap a) h.1,h.2,c⟩
    exact .inl ⟨h.1,h.2,c⟩
  exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)

private theorem seven_sum_root (k : K4Free G) (cap : Cap G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 28) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (top : supportSize G ≤ 33) {r : V → Nat} (L : Links G r)
    (fees : ∀ n, ComparisonFloors.Floor 12 n (ComparisonFloors.val Selection32.reduced12 n))
    {H : Nat} (sz : highCount G = H) (z : AcrossRates)
    (hi : exc (J G) ≤ z.top) (small : z.top ≤ 52) (dh : debt G ≤ 57) :
    0 ≤ sumV (fun v => sevenRoot H z.top (key G v) (degree G v) (r v)
      (Selection.r G v) (Selection.a G v)) := by
  let pen := fun v => Selection.width G -
      2 * neighbours G (fun y => (degree G y : Int) + bareDegree G y) v + highLink G r v
  have old := high_sum k cap sz r pen (fun _ _ => Int.le_refl _)
  have credit := marked_credit k cap
  have swap := seven_swap k cap
  have point (v : V) :
      7 * ((((H : Int) - 2 * (Selection.t G v : Int)) * ((degree G v : Int) + bareDegree G v) +
        2 * (13 - (degree G v : Int)) * Selection.j G v +
        keep (high G v) (highLink G r v - pen v -
          2 * neighbours (marked G) (fun y => 13 + (bareDegree G y : Int)) v)) +
        2 * keep (high G v) (neighbours (marked G) (fun y => 13 + (bareDegree G y : Int)) v) +
        keep (¬ high G v) (2 * (6 - (bareDegree G v : Int)) * Selection.j G v)) -
      keep (high G v) (neighbours G (fun y => (Selection.r G y : Int)) v) +
        ((Selection.t G v : Int) + Selection.j G v) * Selection.r G v ≤
      sevenRoot H z.top (key G v) (degree G v) (r v) (Selection.r G v) (Selection.a G v) +
        266 * keep (high G v) (degree (marked G) v : Int) := by
    have bound := seven_price k cap tables fl ex top L fees z.top hi small dh v
    simp only [sevenRoot,m_eq,j_eq,t_eq,key_high,keep]
    have b : (key G v).b = bareDegree G v := rfl
    rw [b]
    by_cases h : 6 ≤ bareDegree G v <;> simp only [high,h,if_true,if_false,not_true_eq_false,not_false_eq_true,
      linkMax,highLink,pen] at * <;> omega
  have eq := Exterior41.total_le point
  conv_rhs at eq => rw [total_add,total_mul]
  rw [total_add,total_sub,total_mul,total_add,total_add,total_mul] at eq
  dsimp only [highSum] at old
  omega

theorem seven_bound (k : K4Free G) (cap : Cap G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 28) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (top : supportSize G ≤ 33) {r : V → Nat} (L : Links G r)
    (fees : ∀ n, ComparisonFloors.Floor 12 n (ComparisonFloors.val Selection32.reduced12 n))
    {c : Book} (sz : highCount G = c.H) (z : AcrossRates)
    (lo : 67 ≤ z.lim + c.H + supportSize G)
    (hi : exc (J G) ≤ z.top) (small : z.top ≤ 52) (dh : debt G ≤ 57) :
    acrossCost z c.H (supportSize G) (exc (J G)) ≤
      sumV (fun v => sevenBill c z (key G v) (degree G v) (r v)
        (Selection.r G v) (Selection.a G v)) := by
  have n := inactive_count k cap
  have eq : 67 - (c.H : Int) - supportSize G = count (Selection.inactive G) := by omega
  have head := Int.mul_nonneg (Int.natCast_nonneg z.hi) (seven_sum_root k cap tables fl ex top L fees sz z hi small dh)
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
  simp only [sevenBill,m_eq,j_eq]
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

end Across

theorem seven_price_bound {clean : Bool} (few : clean = true → crossing G ≤ 7) (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (H : highCount G = c.H) (L : Links G r) (h : Inputs L) (b : SevenChecked clean c a)
    (ok : PrivOK c) {loss : Int}
    (cost : acrossCost a c.H (supportSize G) (exc (J G)) ≤ Exterior41.total (fun v =>
      sevenBill c a (key G v) (degree G v) (r v) (Selection.r G v) (Selection.a G v)))
    (cut : scale * (3 * loss) - livePrice c G + c.one -
      acrossCost a c.H (supportSize G) (exc (J G)) ≤ c.f.cut) :
    scale * (wScore G r loss - 87 * 1336) ≤ weightedUpper c := by
  let bonus := fun v =>
    sevenBill c a (key G v) (degree G v) (r v) (Selection.r G v) (Selection.a G v)
  have p := profile_of_contacts k cap L h.floors h.retention h.eleven h.twelve h.five
  refine weighted_lift (c := c) (n := 10^16) (m := c.f.bare) (l := c.f.mark)
    k cap H L h b.checks bonus ?_ ?_ ok cut
  · intro v
    obtain ⟨group,variant⟩ := listed k cap p v
    obtain ⟨hr,ha,h8⟩ := across_domain k cap v
    refine b.vertex _ group _ variant (legal_occurs k stop p v) _ _ hr ha h8 ?_
    intro cl off
    exact seven_degree k stop (few cl) v (fun hv => Bool.noConfusion
      (((key_active G v).mpr hv).symm.trans off))
  · have x : Exterior41.total (atBare c G) ≤ 435 * (c.f.bare : Int) :=
      bare_bound (c := loose c) k cap p b.checks
    have y : Exterior41.total (atMark c G) ≤ 435 * (c.f.mark : Int) :=
      mark_bound (c := loose c) k cap p b.checks
    exact Int.add_le_add (Int.add_le_add x y) cost

end Erdos151.Order67.Master
