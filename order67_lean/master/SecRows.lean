import order67_lean.master.SecCheck
import order67_lean.master.SecBound

/-! Keep the exact ambient width in the sum over pure high roots.
The width and the number of mixed highs enter the correction with
the same sign in each of the two ranges. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
local notation "sumV" => Exterior41.total
variable {G : Host}

namespace Across
open private t_eq from order67_lean.master.AcrossRows
open private Erdos151.Order67.Master.across_floor_le from order67_lean.master.AcrossRows

private theorem exact_pure (k : K4Free G) (cap : Cap G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (top : supportSize G ≤ 37) {r : V → Nat} (L : Links G r)
    (fees : ∀ n, ComparisonFloors.Floor 12 n (ComparisonFloors.val Selection32.reduced12 n))
    {H : Nat} (sz : Reduction.highCount G = H) (z : AcrossRates)
    (hi : exc (J G) ≤ z.top ∧ z.top ≤ 32) :
    0 ≤ sumV (fun v => baseSec H z.top (key G v) (degree G v)
      (Selection.r G v) (Selection.a G v) (Selection.width G)) +
      sumV (fun v => sumV (fun w => keep (Reduction.Bare G v w) (mixedEdge (key G v) (key G w)))) := by
  let pen := fun v => if (key G v).pure then
    acrossFloor z.top (degree G v) (Selection.r G v + Selection.a G v) else Selection.width G
  let w := fun y => (degree G y : Int) + Reduction.bareDegree G y
  let cost := fun v => sumV (fun y => keep (Reduction.Bare G v y) (mixedEdge (key G v) (key G y)))
  have point (v : V) : 2 * keep (high G v) (neighbours (Selection.bareNet G) w v) +
      keep (high G v) (pen v) ≤ keep (high G v) (Selection.width G) + cost v := by
    by_cases h : high G v
    · have h' := (key_high G v).mpr h
      simp only [keep,if_pos h]
      by_cases pure : (key G v).pure = true
      · obtain ⟨j,drop,price⟩ := high_price k cap tables fl ex top L fees v
        have bound := Erdos151.Order67.Master.across_floor_le (m := z.top) (v := 0)
          (u := Selection.r G v + Selection.a G v) (d := degree G v) (j := j) hi.2
          (by rw [Nat.add_zero]; omega)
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
        simp only [same,zero,pen,pure,if_true,Int.add_zero]
        rw [blank,Int.add_zero] at price
        have pr : pen v ≤ Selection.width G - 2 * neighbours G w v := by
          simp only [pen,pure,if_true]
          exact Int.le_trans bound price
        simp only [pen,pure,if_true] at pr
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
      simp only [pen,if_neg pure]
      omega
    have h' : (key G v).high = false := Bool.eq_false_iff.mpr fun yes => h ((key_high G v).mp yes)
    simp [keep,h,cost,mixedEdge,h']
  have bound := Exterior41.total_le point
  rw [total_add,total_add,total_keep,total_mul,high_swap] at bound
  have size : count (high G) = H := sz
  rw [size] at bound
  have eq : sumV (fun v => baseSec H z.top (key G v) (degree G v)
      (Selection.r G v) (Selection.a G v) (Selection.width G)) =
      (H : Int) * Selection.width G -
      2 * sumV (fun v => (into (Selection.bareNet G) (high G) v : Int) * w v) -
      sumV (fun v => keep (high G v) (pen v)) := by
    unfold Selection.width
    rw [← total_mul,← total_mul,← total_sub,← total_sub]
    apply total_congr
    intro v
    simp only [baseSec,Int.sub_mul,Int.mul_assoc,t_eq,key_high,keep,pen]
    by_cases h : 6 ≤ Reduction.bareDegree G v <;> simp only [high,h,if_true,if_false] <;> rfl
  rw [eq]
  change 0 ≤ _ + sumV cost
  omega

def mixedSec (G : Host) (v : V) : Prop :=
  (key G v).high = true ∧ ¬ (key G v).pure = true

def regionSec (G : Host) (s : Bool) : Prop :=
  if s then count (mixedSec G) ≤ 2 else 3 ≤ count (mixedSec G)

theorem sum_sec (k : K4Free G) (cap : Cap G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (top : supportSize G ≤ 37) {r : V → Nat} (L : Links G r)
    (fees : ∀ n, ComparisonFloors.Floor 12 n (ComparisonFloors.val Selection32.reduced12 n))
    {H : Nat} (sz : Reduction.highCount G = H) (z : AcrossRates)
    (hi : exc (J G) ≤ z.top ∧ z.top ≤ 32)
    (width : 1330 ≤ Selection.width G ∧ Selection.width G ≤ 1478)
    {s : Bool} (reg : regionSec G s) :
    countSec s * (Selection.width G - feeSec s) ≤
      sumV (fun v => baseSec H z.top (key G v) (degree G v)
        (Selection.r G v) (Selection.a G v) (feeSec s)) +
      sumV (fun v => sumV (fun y => keep (Reduction.Bare G v y) (mixedEdge (key G v) (key G y)))) := by
  have exactPrice := exact_pure k cap tables fl ex top L fees sz z hi
  have eq (v : V) :
      baseSec H z.top (key G v) (degree G v) (Selection.r G v) (Selection.a G v) (feeSec s) =
      baseSec H z.top (key G v) (degree G v) (Selection.r G v) (Selection.a G v) (Selection.width G) +
      keep (mixedSec G v) (Selection.width G - feeSec s) := by
    by_cases hv : (key G v).high = true <;> by_cases pure : (key G v).pure = true <;>
      simp [baseSec,keep,mixedSec,hv,pure]
  rw [total_congr eq,total_add,total_keep]
  have marg : countSec s * (Selection.width G - feeSec s) ≤
      (count (mixedSec G) : Int) * (Selection.width G - feeSec s) := by
    cases s
    · simp only [regionSec,countSec,feeSec,Bool.false_eq_true,if_false] at reg ⊢
      exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    · simp only [regionSec,countSec,feeSec,if_true] at reg ⊢
      have := Int.mul_le_mul_of_nonneg_right
        (show (count (mixedSec G) : Int) ≤ 2 by omega)
        (show 0 ≤ -(Selection.width G - 1478) by omega)
      rw [Int.mul_neg,Int.mul_neg] at this
      omega
  omega

end Across
open Across
theorem sec_price {G : Host} {r : V → Nat} {c : Book} {a : AcrossRates} {s : Bool} {α : Nat}
    (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (H : Reduction.highCount G = c.H) (L : Links G r) (h : Inputs L) (b : SecChecked c a s α)
    (ok : PrivOK c) {loss : Int}
    (cost : acrossCost a c.H (supportSize G) (exc (J G)) ≤ sumV (fun v =>
      acrossBill c a (key G v) (degree G v) (r v) (Selection.r G v) (Selection.a G v)))
    (mark : -16 ≤ sumV (fun v => debitSec (key G v) (degree G v) (Selection.a G v)))
    (pure : countSec s * (Selection.width G - feeSec s) ≤ sumV (fun v => baseSec c.H a.top (key G v) (degree G v)
      (Selection.r G v) (Selection.a G v) (feeSec s)) +
      sumV (fun v => sumV (fun w => keep (Reduction.Bare G v w) (mixedEdge (key G v) (key G w)))))
    (cut : scale * (3 * loss) - livePrice c G + c.one -
      (acrossCost a c.H (supportSize G) (exc (J G)) - 15000000000 * (countSec s * feeSec s) - (α:Int)*16) ≤ c.f.cut) :
    scale * (wScore G r loss - 87 * 1336) ≤ weightedUpper c := by
  let bonus := fun v =>
    billSec c a s α (key G v) (degree G v) (r v) (Selection.r G v) (Selection.a G v)
  have p := profile_of_contacts k cap L h.floors h.retention h.eleven h.twelve h.five
  refine weighted_lift (c := c) (n := 10^16) (m := c.f.bare) (l := c.f.mark)
    k cap H L h b.checks bonus ?_ ?_ ok cut
  · intro v
    obtain ⟨group,variant⟩ := listed k cap p v
    obtain ⟨hr,ha,h8⟩ := across_domain k cap v
    refine b.vertex _ group _ variant (legal_occurs k stop p v) _ _ hr ha h8 ?_
    intro db
    change Reduction.bareDegree G v = 13 at db
    have := degree_le k cap v
    have := degree_split G v
    exact fourLow k cap stop v (by omega) db
  · have x := mixed_bare_bound k cap p c 15000000000 b.pair
    have y : sumV (atMark c G) ≤ 435 * (c.f.mark : Int) :=
      mark_bound (c := loose c) k cap p b.checks
    have z := Int.mul_le_mul_of_nonneg_left mark (Int.natCast_nonneg α)
    rw [Int.mul_sub] at pure
    have bkey (v : V) : (key G v).b = Reduction.bareDegree G v := rfl
    simp only [bonus,billSec,total_add,total_mul,total_sub,bkey]
    unfold atBare
    unfold Selection.width at pure
    rw [total_add] at pure
    omega

end Erdos151.Order67.Master
