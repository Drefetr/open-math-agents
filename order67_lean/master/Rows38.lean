import order67_lean.master.ExposedPair38
import order67_lean.master.Width38
import order67_lean.master.SevenFrontRows37
import order67_lean.master.SevenStep37
import order67_lean.master.SevenRows
import order67_lean.master.FrontRows35

/-! The pure comparisons retain the first-step saving. Bound the
sum of the additional incidence charges by the existing high-root
swap, using nonnegativity at each mixed root. -/
namespace Erdos151.Order67.Master
open LiveDeletion
open Reduction Exterior41 LowerPrices Lower33 Across
open scoped Classical
local notation "sumV" => Exterior41.total
variable {G : Host}

open private t_eq m_eq j_eq from order67_lean.master.AcrossRows
open private seven_swap from order67_lean.master.SevenRows

open private seven_floor37_le from order67_lean.master.SevenStep37
open private exterior_unit37 from order67_lean.master.SevenFrontRows37

theorem seven_price38 (k : K4Free G) (cap : Cap G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 28) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    {n : Nat} (top : supportSize G ≤ n ∨ (n = 28 ∧ supportSize G ≤ 30 ∧
      exc (J G) ≤ 28 ∧ ∀ Q, Witness G Q → 22 ≤ exc Q)) (sz : n ≤ 30) {r : V → Nat} (L : Links G r)
    (fees : ∀ n, ComparisonFloors.Floor 12 n (ComparisonFloors.val Selection32.reduced12 n))
    (t : Nat) (hi : exc (J G) ≤ t) (dh : debt G ≤ 61) (x : V) :
    sevenFloor37 n t (degree G x) (Selection.r G x) (Selection.a G x) - 4 ≤
      7 * (Selection.width G - 2 * neighbours G (fun v => (degree G v : Int) + Reduction.bareDegree G v) x +
        highLink G r x) + neighbours G (fun v => (Selection.r G v : Int)) x := by
  have walk : ∃ (z : Nat) (S : Set67), Colourable (inherited G S) ∧
      (∀ v, S v → highExterior G x v) ∧ count S + z + degree G x = 66 ∧
      (z = 0 ∨ (z + 28 + (Selection.r G x + Selection.a G x) ≤ n + 1 ∧
        sevenDrop (Selection.r G x) (Selection.a G x) + 18 + 8*((z : Int)-1) ≤ exc (J G))) ∧
      residual G S + 16*(z : Int) ≤ residual G (highExterior G x) ∧
      7 * residual G S + 112*(z : Int) + (if z = 0 then 0 else 149) ≤
        7 * residual G (highExterior G x) + liveDebt G (highExterior G x) := by
    rcases top with small | ⟨rfl,h,e,b⟩
    · obtain ⟨j,S,good,sub,card,upper,paid,bonus⟩ := seven_walk k cap tables fl ex (by omega) x
      exact ⟨j,S,good,sub,card,by omega,paid,bonus⟩
    exact seven_walk37 k cap tables fl b h e x
  obtain ⟨j,S,good,sub,card,upper,paid,bonus⟩ := walk
  have lower := high_terminal cap sub good (fees _)
  have link := high_link L x
  have mass := high_width G x
  have floor : sevenFloor37 n t (degree G x) (Selection.r G x) (Selection.a G x) ≤
      sevenValue (degree G x) j := seven_floor37_le sz (by omega)
  unfold sevenValue minimum12 at floor
  rw [show 66 - degree G x - j = count S by omega] at floor
  have debtBound := seven_debt k cap x
  have pos : 0 ≤ neighbours G (fun v => (Selection.r G v : Int)) x := by
    rw [← total_zero]
    apply Exterior41.total_le
    intro v
    unfold keep
    split
    · exact Int.natCast_nonneg _
    exact Int.le_refl _
  split at floor <;> split at bonus <;> omega

theorem sum_pureWidth38 (k : K4Free G) (cap : Cap G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 28) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    {n : Nat} (top : supportSize G ≤ n ∨ (n = 28 ∧ supportSize G ≤ 30 ∧
      exc (J G) ≤ 28 ∧ ∀ Q, Witness G Q → 22 ≤ exc Q)) (ns : n ≤ 30) {r : V → Nat} (L : Links G r)
    (fees : ∀ n, ComparisonFloors.Floor 12 n (ComparisonFloors.val Selection32.reduced12 n))
    {H : Nat} (sz : Reduction.highCount G = H) (z : AcrossRates)
    (hi : exc (J G) ≤ z.top) (db : debt G ≤ 61)
    {w0 : Int} (width : w0 ≤ Selection.width G) :
    0 ≤ sumV (fun v => pureWidth38 w0 H n z.top (key G v) (degree G v)
      (Selection.r G v) (Selection.a G v)) +
      7 * sumV (fun v => sumV (fun w => keep (Reduction.Bare G v w) (mixedEdge (key G v) (key G w)))) := by
  let pen := fun v => if (key G v).pure then
    sevenFloor37 n z.top (degree G v) (Selection.r G v) (Selection.a G v) - 4 else 7 * w0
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
      · have price := seven_price38 k cap tables fl ex top ns L fees z.top hi db v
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
        change sevenFloor37 _ _ _ _ _ - 4 ≤ 7 * (Selection.width G - 2 * neighbours G w v) + charge v at price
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
  have eq : sumV (fun v => pureWidth38 w0 H n z.top (key G v) (degree G v)
      (Selection.r G v) (Selection.a G v)) =
      7 * ((H : Int) * Selection.width G -
      2 * sumV (fun v => (into (Selection.bareNet G) (high G) v : Int) * w v)) -
      sumV (fun v => keep (high G v) (pen v)) +
      sumV (fun v => ((Selection.t G v : Int) + Selection.j G v) * Selection.r G v) := by
    unfold Selection.width
    rw [← total_mul,← total_mul,← total_sub,← total_mul,← total_sub,← total_add]
    apply total_congr
    intro v
    simp only [pureWidth38,Int.sub_mul,Int.mul_assoc,t_eq,m_eq,j_eq,key_high,keep,pen]
    by_cases h : 6 ≤ Reduction.bareDegree G v <;> simp only [high,h,if_true,if_false] <;> rfl
  have swap := seven_swap k cap
  rw [eq]
  change 0 ≤ _ + 7 * sumV cost
  unfold charge at bound
  omega

open private inactive_capacity from order67_lean.master.FrontRows35

/-- Each mixed root contributes seven copies of the difference
between actual width and the chosen common lower bound. -/
theorem shift38 (G : Host) (H n t k : Nat) (w : Int)
    (counted : k ≤ count (Initial34.mixed G)) (low : w ≤ Selection.width G) :
    7 * (k : Int) * (Selection.width G - w) +
      sumV (fun v => pureWidth38 (Selection.width G) H n t (key G v) (degree G v)
        (Selection.r G v) (Selection.a G v)) ≤
      sumV (fun v => pureWidth38 w H n t (key G v) (degree G v)
        (Selection.r G v) (Selection.a G v)) := by
  have mul : 7 * (k : Int) * (Selection.width G - w) ≤
      (count (Initial34.mixed G) : Int) * (7 * (Selection.width G - w)) := by
    rw [Int.mul_comm 7,Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr counted) (by omega)
  refine Int.le_trans (Int.add_le_add_right mul _) ?_
  rw [← total_keep,← total_add]
  apply total_le
  intro v
  simp only [pureWidth38,keep,key_high,key_pure,Initial34.mixed,high,
    WitnessCore.support_iff_degree_pos]
  split_ifs <;> omega

theorem width38_price {r : V → Nat} {c : Book} {a : AcrossRates} {s : FrontRates}
    (k : K4Free G) (cap : Cap G) (stop : NoSigning G) (done : Complete G)
    (H : Reduction.highCount G = c.H) {w0 : Int} {m : Nat}
    (noE : s.ext = 0)
    (room : 67 ≤ a.lim + c.H + supportSize G)
    (L : Links G r) (h : Inputs L) (b : Width38Checked c a s w0 m)
    (ok : PrivOK c) {loss : Int}
    (cost : acrossCost a c.H (supportSize G) (exc (J G)) ≤ sumV (fun v =>
      acrossBill c a (key G v) (degree G v) (r v) (Selection.r G v) (Selection.a G v)))
    {mix : Nat} (rate : m = s.q * (7 * mix))
    (pure : 7 * (mix : Int) * (Selection.width G - w0) ≤ sumV (fun v => pureWidth38 w0 c.H (29-a.lim) a.top (key G v) (degree G v)
      (Selection.r G v) (Selection.a G v)) +
      7 * sumV (fun v => sumV (fun w => keep (Reduction.Bare G v w) (mixedEdge (key G v) (key G w)))))
    (cut : scale * (3 * loss) - livePrice c G + c.one -
      (acrossCost a c.H (supportSize G) (exc (J G)) + s.unit * (count (exposed G) : Int) -
        (m : Int) * w0) ≤ c.f.cut) :
    scale * (wScore G r loss - 87 * 1336) ≤ weightedUpper c := by
  let bonus := fun v =>
    width38Bill w0 m c a s (key G v) (degree G v) (r v) (Selection.r G v) (Selection.a G v)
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
    have u := Int.mul_le_mul_of_nonneg_left pure (Int.natCast_nonneg s.q)
    have eq : (s.q : Int) * (7 * (mix : Int) * (Selection.width G - w0)) =
        (m : Int) * Selection.width G - (m : Int) * w0 := by
      rw [rate,Nat.cast_mul,Nat.cast_mul,← Int.mul_assoc,Int.mul_sub]
      rfl
    have w := exterior_unit37 k cap stop s noE
    rw [eq,Int.mul_add] at u
    simp only [bonus,width38Bill,total_add,total_sub,total_mul]
    unfold Selection.width at u
    rw [total_add] at u
    simp only [show ∀ v, (key G v).b = Reduction.bareDegree G v from fun _ => rfl]
    rw [Nat.cast_mul,show ((7:Nat):Int) = 7 by rfl,Int.mul_comm 7,Int.mul_assoc] at x
    unfold atBare
    omega

end Erdos151.Order67.Master
