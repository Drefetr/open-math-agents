import order67_lean.master.SevenWidth37
import order67_lean.master.SevenStep37
import order67_lean.master.SevenRows
import order67_lean.master.FrontRows35

/-! The pure comparisons retain the first-step saving. Bound the
sum of the additional incidence charges by the existing high-root
swap, using nonnegativity at each mixed root. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33 Across
open scoped Classical
local notation "sumV" => Exterior41.total
variable {G : Host}

open private t_eq m_eq j_eq from order67_lean.master.AcrossRows
open private seven_swap from order67_lean.master.SevenRows

theorem sum_pureWidth37 (k : K4Free G) (cap : Cap G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 28) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    {n : Nat} (top : supportSize G ≤ n ∨ (n = 28 ∧ supportSize G ≤ 30 ∧
      exc (J G) ≤ 28 ∧ ∀ Q, Witness G Q → 22 ≤ exc Q)) (ns : n ≤ 30) {r : V → Nat} (L : Links G r)
    (fees : ∀ n, ComparisonFloors.Floor 12 n (ComparisonFloors.val Selection32.reduced12 n))
    {H : Nat} (sz : Reduction.highCount G = H) (z : AcrossRates)
    (hi : exc (J G) ≤ z.top) (db : debt G ≤ 57)
    {w0 : Int} (width : w0 ≤ Selection.width G) :
    0 ≤ sumV (fun v => pureWidth37 w0 H n z.top (key G v) (degree G v)
      (Selection.r G v) (Selection.a G v)) +
      7 * sumV (fun v => sumV (fun w => keep (Reduction.Bare G v w) (mixedEdge (key G v) (key G w)))) := by
  let pen := fun v => if (key G v).pure then
    sevenFloor37 n z.top (degree G v) (Selection.r G v) (Selection.a G v) else 7 * w0
  let w := fun y => (degree G y : Int) + Reduction.bareDegree G y
  let charge := fun v => neighbours G (fun y => (Selection.r G y : Int)) v
  let cost := fun v => sumV (fun y => keep (Reduction.Bare G v y) (mixedEdge (key G v) (key G y)))
  have point (v : V) : 14 * keep (high G v) (neighbours (Selection.bareNet G) w v) +
      keep (high G v) (pen v) ≤ 7 * keep (high G v) (Selection.width G) + 7 * cost v +
      keep (high G v) (charge v) := by
    by_cases h : high G v
    · have h' := (key_high G v).mpr h
      simp only [keep,if_pos h]
      by_cases pure : (key G v).pure = true
      · have price := seven_price37 k cap tables fl ex top ns L fees z.top hi db v
        have blank : highLink G r v = 0 := by simp [highLink,(key_pure G v).mp pure]
        have same : neighbours (Selection.bareNet G) w v = neighbours G w v := by
          apply total_congr
          intro y
          have e : (Selection.bareNet G).adj v y ↔ G.adj v y := by
            refine ⟨fun a => a.1,fun a => ⟨a,?_⟩⟩
            intro tri
            have pos : 0 < degree (marked G) v :=
              WitnessCore.support_iff_degree_pos.mp ⟨y,a,tri⟩
            have := (key_pure G v).mp pure
            omega
          simp [e]
        have zero : cost v = 0 := by simp [cost,mixedEdge,pure,keep]
        simp only [same,zero,pen,pure,if_true]
        rw [blank,Int.add_zero] at price
        change sevenFloor37 _ _ _ _ _ ≤ 7 * (Selection.width G - 2 * neighbours G w v) + charge v at price
        omega
      have cover : 2 * neighbours (Selection.bareNet G) w v ≤ cost v := by
        rw [neighbours,← total_mul]
        apply Exterior41.total_le
        intro y
        have b : (key G y).b = Reduction.bareDegree G y := rfl
        have np := Bool.eq_false_iff.mpr pure
        change 2 * keep (Reduction.Bare G v y) (w y) ≤ _
        by_cases adj : Reduction.Bare G v y
        · simp only [keep,if_pos adj,mixedEdge,h',np,Bool.not_false,Bool.and_true,if_true,b,w]
          have := degree_le k cap y
          split
          next py =>
            have := (key_pure G y).mp py
            have := degree_split G y
            omega
          omega
        simp [keep,adj]
      have pos : 0 ≤ charge v := by
        rw [← total_zero]
        apply Exterior41.total_le
        intro v
        unfold keep
        split
        · exact Int.natCast_nonneg _
        exact Int.le_refl _
      simp only [pen,if_neg pure]
      omega
    have h' : (key G v).high = false := Bool.eq_false_iff.mpr fun yes => h ((key_high G v).mp yes)
    simp [keep,h,cost,mixedEdge,h']
  have bound := Exterior41.total_le point
  rw [total_add,total_add,total_add,total_mul,total_mul,total_mul,total_keep,high_swap] at bound
  have size : count (high G) = H := sz
  rw [size] at bound
  have eq : sumV (fun v => pureWidth37 w0 H n z.top (key G v) (degree G v)
      (Selection.r G v) (Selection.a G v)) =
      7 * ((H : Int) * Selection.width G -
      2 * sumV (fun v => (into (Selection.bareNet G) (high G) v : Int) * w v)) -
      sumV (fun v => keep (high G v) (pen v)) +
      sumV (fun v => ((Selection.t G v : Int) + Selection.j G v) * Selection.r G v) := by
    unfold Selection.width
    rw [← total_mul,← total_mul,← total_sub,← total_mul,← total_sub,← total_add]
    apply total_congr
    intro v
    simp only [pureWidth37,Int.sub_mul,Int.mul_assoc,t_eq,m_eq,j_eq,key_high,keep,pen]
    by_cases h : 6 ≤ Reduction.bareDegree G v <;> simp only [high,h,if_true,if_false] <;> rfl
  have swap := seven_swap k cap
  rw [eq]
  change 0 ≤ _ + 7 * sumV cost
  unfold charge at bound
  omega

private theorem exterior_unit37 (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (s : FrontRates) (noE : s.ext = 0) :
    s.unit * (count (exposed G) : Int) ≤ sumV (fun v =>
      exteriorCharge s (key G v) (degree G v) (Selection.a G v)) := by
  have eq (v : V) :
      exteriorCharge s (key G v) (degree G v) (Selection.a G v) =
      keep (exposed G v) s.unit +
      (s.peel:Int) * keep (exposed G v) ((degree (marked G) v : Int) +
        Selection.a G v - (if high G v then 9 else 8)) +
      (s.ext:Int) * keep (exposed G v) ((Selection.a G v : Int) - degree (marked G) v) := by
    have m := degree_split G v
    have z : degree G v - (key G v).b = degree (marked G) v := by
      change degree G v - Reduction.bareDegree G v = _
      omega
    have positive : (key G v).b < degree G v ↔ support (marked G) v := by
      refine Iff.trans ?_ WitnessCore.support_iff_degree_pos.symm
      change Reduction.bareDegree G v < degree G v ↔ _
      omega
    have live : (key G v).a = false ↔ ¬ active G v := by simp [key]
    have big : (key G v).high = true ↔ high G v := key_high G v
    have hit : ((key G v).a = false ∧ (key G v).b < degree G v) ↔ exposed G v :=
      and_congr live positive
    simp only [exteriorCharge,z,hit,big]
    by_cases hv : exposed G v <;> simp [keep,hv]
  have p := Int.mul_nonneg (Int.natCast_nonneg s.peel) (peel35 k cap stop)

  rw [total_congr eq,total_add,total_add,total_keep,total_mul,total_mul]
  rw [noE,Int.natCast_zero,Int.zero_mul,Int.add_zero,Int.mul_comm s.unit]
  omega

open private inactive_capacity from order67_lean.master.FrontRows35

theorem width37_price {r : V → Nat} {c : Book} {a : AcrossRates} {s : FrontRates}
    (k : K4Free G) (cap : Cap G) (stop : NoSigning G) (done : Complete G)
    (H : Reduction.highCount G = c.H) {w0 : Int} {m : Nat}
    (noE : s.ext = 0)
    (room : 67 ≤ a.lim + c.H + supportSize G)
    (L : Links G r) (h : Inputs L) (b : Width37Checked c a s w0 m)
    (ok : PrivOK c) {loss : Int}
    (cost : acrossCost a c.H (supportSize G) (exc (J G)) ≤ sumV (fun v =>
      acrossBill c a (key G v) (degree G v) (r v) (Selection.r G v) (Selection.a G v)))
    (pure : 0 ≤ sumV (fun v => pureWidth37 w0 c.H (30-a.lim) a.top (key G v) (degree G v)
      (Selection.r G v) (Selection.a G v)) +
      7 * sumV (fun v => sumV (fun w => keep (Reduction.Bare G v w) (mixedEdge (key G v) (key G w)))))
    (cut : scale * (3 * loss) - livePrice c G + c.one -
      (acrossCost a c.H (supportSize G) (exc (J G)) + s.unit * (count (exposed G) : Int) -
        (m : Int) * Selection.width G) ≤ c.f.cut) :
    scale * (wScore G r loss - 87 * 1336) ≤ weightedUpper c := by
  let bonus := fun v =>
    width37Bill w0 m c a s (key G v) (degree G v) (r v) (Selection.r G v) (Selection.a G v)
  have p := profile_of_contacts k cap L h.floors h.retention h.eleven h.twelve h.five
  refine weighted_lift (c := c) (n := 10^16) (m := c.f.bare) (l := c.f.mark)
    k cap H L h b.checks bonus ?_ ?_ ok cut
  · intro v
    obtain ⟨group,variant⟩ := listed k cap p v
    obtain ⟨hr,ha,h8⟩ := across_domain k cap v
    refine b.vertex _ group _ variant (legal_occurs k stop p v) _ _ hr ha (degree_ge k cap done v) h8 ?_ ?_
    · intro db
      change Reduction.bareDegree G v = 13 at db
      have := degree_le k cap v
      have := degree_split G v
      exact fourLow k cap stop v (by omega) db
    have := inactive_count k cap
    exact Nat.le_trans (inactive_capacity k cap v) (by omega)
  · have x := mixed_bare_bound k cap p c (7*s.q) b.pair
    have y : sumV (atMark c G) ≤ 435 * (c.f.mark : Int) :=
      mark_bound (c := loose c) k cap p b.checks
    have u := Int.mul_nonneg (Int.natCast_nonneg s.q) pure
    have w := exterior_unit37 k cap stop s noE
    rw [Int.mul_add] at u
    simp only [bonus,width37Bill,total_add,total_sub,total_mul]
    unfold Selection.width
    rw [total_add]
    simp only [show ∀ v, (key G v).b = Reduction.bareDegree G v from fun _ => rfl]
    rw [Nat.cast_mul,show ((7:Nat):Int) = 7 by rfl,Int.mul_comm 7,Int.mul_assoc] at x
    unfold atBare
    omega

end Erdos151.Order67.Master
