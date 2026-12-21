import order67_lean.master.FrontRows35
import order67_lean.master.Frontier36
import order67_lean.master.PeelTuran36

/-! Applying the exterior price to the actual inactive and mixed vertices. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices Across
open scoped Classical
local notation "sumV" => Exterior41.total

variable {G : Host}

private theorem exterior_total (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 36) (s : FrontRates) :
    exteriorCost s (count (exposed G)) ≤ sumV (fun v =>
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
  have u := Int.mul_le_mul_of_nonneg_left (exposedTuran36 k cap stop done h).2
    (Int.natCast_nonneg s.ext)
  rw [Int.mul_neg] at u
  rw [total_congr eq,total_add,total_add,total_keep,total_mul,total_mul]
  unfold exteriorCost
  rw [Int.mul_comm s.unit]
  omega

open private inactive_capacity from order67_lean.master.FrontRows35

theorem frontier36_price {r : V → Nat} {c : Book} {a : AcrossRates} {s : FrontRates}
    (k : K4Free G) (cap : Cap G) (stop : NoSigning G) (done : Complete G)
    (H : Reduction.highCount G = c.H) (hi : c.H = 36)
    (room : 67 ≤ a.lim + c.H + supportSize G)
    (L : Links G r) (h : Inputs L) (b : Frontier36Checked c a s)
    (ok : PrivOK c) {loss : Int}
    (cost : acrossCost a c.H (supportSize G) (exc (J G)) ≤ sumV (fun v =>
      acrossBill c a (key G v) (degree G v) (r v) (Selection.r G v) (Selection.a G v)))
    (pure : 0 ≤ sumV (fun v => baseSec c.H a.top (key G v) (degree G v)
      (Selection.r G v) (Selection.a G v) 1322) +
      sumV (fun v => sumV (fun w => keep (Reduction.Bare G v w) (mixedEdge (key G v) (key G w)))))
    (cut : scale * (3 * loss) - livePrice c G + c.one -
      (acrossCost a c.H (supportSize G) (exc (J G)) +
        exteriorCost s (count (exposed G))) ≤ c.f.cut) :
    scale * (wScore G r loss - 87 * 1336) ≤ weightedUpper c := by
  let bonus := fun v =>
    frontier36Bill c a s (key G v) (degree G v) (r v) (Selection.r G v) (Selection.a G v)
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
  · have x := mixed_bare_bound k cap p c s.q b.pair
    have y : sumV (atMark c G) ≤ 435 * (c.f.mark : Int) :=
      mark_bound (c := loose c) k cap p b.checks
    have u := Int.mul_nonneg (Int.natCast_nonneg s.q) pure
    have w := exterior_total k cap stop done (H.trans hi) s
    rw [Int.mul_add] at u
    simp only [bonus,frontier36Bill,boost36Bill,total_add,total_mul]
    unfold atBare
    omega

end Erdos151.Order67.Master
