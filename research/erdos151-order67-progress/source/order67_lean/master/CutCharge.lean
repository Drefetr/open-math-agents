import order67_lean.master.CutPrice
import order67_lean.master.SevenRows
import order67_lean.master.MixedSh

/-! Transfer the endpoint test to the actual bare graph. -/
namespace Erdos151.Order67.Master.CutPrice
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
open private sum_ends from order67_lean.lowerprices.EdgeBounds
open private across_floor_le from order67_lean.master.AcrossRows
noncomputable section
local notation "sumV" => Exterior41.total
variable {G : Host} {c : Book} {p : Plan} {a : AcrossRates} {r : V → Nat}

def actual (G : Host) (v : V) : Int := (degree G v : Int) + Reduction.bareDegree G v

def miss (G : Host) (v : V) : Int :=
  if (key G v).pure then 0 else 13 - (degree G v : Int)

theorem charged (p : Plan) (G : Host) (x : V) :
    neighbours (Selection.bareNet G) (fun v => charge p (key G x) (key G v)) x =
      (p.bid (key G x) : Int) * (2 * neighbours (Selection.bareNet G) (actual G) x) +
      (p.bid (key G x) : Int) * (2 * neighbours (Selection.bareNet G) (miss G) x) := by
  rw [← Int.mul_add,← Int.mul_add,← neighbours_add,← neighbours_mul,← neighbours_mul]
  apply total_congr
  intro v
  have h : ((key G v).b : Int) +
      (if (key G v).pure then (key G v).b else 13 : Nat) = actual G v + miss G v := by
    have := degree_split G v
    simp only [actual,miss,show (key G v).b = Reduction.bareDegree G v by rfl]
    by_cases z : (key G v).pure = true
    · have := (key_pure G v).mp z
      simp only [if_pos z]
      omega
    simp only [if_neg z]
    omega
  simp only [charge,h]

theorem pure_bound (f : Facts G) (l : Lower) (tables : ShortTables)
    (sz : supportSize G ≤ 33) (e : exc (J G) ≤ 30) (L : Links G r)
    (x : V) (pr : degree G x = Reduction.bareDegree G x) :
    2 * neighbours (Selection.bareNet G) (actual G) x ≤
      Selection.width G - acrossFloor 30 (degree G x) (Selection.r G x) := by
  obtain ⟨j,drop,bill⟩ := high_price f.free f.cap tables f.floor f.individual
    (by omega) L (Selection32.validReduced12 l.nine l.ten) x
  have floor := across_floor_le (m := 30) (u := Selection.r G x) (v := Selection.a G x)
    (d := degree G x) (j := j) (by decide) (drop.imp_right fun h => Int.le_trans h.2 e)
  have z : degree (marked G) x = 0 := by have := degree_split G x; omega
  have link : highLink G r x = 0 := by simp [highLink,z]
  rw [link] at bill
  change minimum12 (degree G x) j ≤ Selection.width G - 2 * neighbours G (actual G) x + 0 at bill
  rw [pure_neighbours pr]
  omega

theorem income (f : Facts G) (l : Lower) (tables : ShortTables)
    (stop : NoSigning G) (sz : supportSize G ≤ 33) (e : exc (J G) ≤ 30)
    (L : Links G r) (profile : LocalProfile G r) (b : Passed c a p)
    (top : Selection.width G ≤ p.top) :
    sumV (fun x => neighbours (Selection.bareNet G)
      (fun v => charge p (key G x) (key G v)) x) ≤
    sumV (fun x => adj p (key G x) (degree G x) (Selection.r G x)) := by
  let B := Selection.bareNet G
  have row (x : V) :
      neighbours B (fun v => charge p (key G x) (key G v)) x ≤
      (p.bid (key G x) : Int) * (p.top - acrossFloor 30 (degree G x) (Selection.r G x)) +
      (p.cap : Int) * (2 * keep (high G x) (neighbours B (miss G) x)) := by
    rw [charged]
    obtain ⟨cap,small⟩ := b.cap _ (listed f.free f.cap profile x).1
    have pos : 0 ≤ 2 * neighbours B (miss G) x := by
      have le : 0 ≤ neighbours B (miss G) x := by
        rw [← total_zero]
        apply Exterior41.total_le
        intro v
        have := degree_le f.free f.cap v
        unfold keep miss
        split
        · split <;> omega
        omega
      omega
    by_cases big : 10 ≤ Reduction.bareDegree G x
    · have pr : degree G x = Reduction.bareDegree G x :=
        heavy_pure f.free stop (by
          have := degree_le f.free f.cap x
          have := degree_split G x
          omega)
      have y : high G x := show 6 ≤ Reduction.bareDegree G x by omega
      rw [keep,if_pos y]
      exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left
          (by have := pure_bound f l tables sz e L x pr; omega) (Int.natCast_nonneg _))
        (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr cap) pos)
    rw [small (show Reduction.bareDegree G x < 10 by omega)]
    simp only [Int.natCast_zero,Int.zero_mul,Int.zero_add]
    apply Int.mul_nonneg (Int.natCast_nonneg _)
    unfold keep
    split <;> omega
  have le := Exterior41.total_le row
  rw [total_add,total_mul,total_mul,high_swap] at le
  apply Int.le_trans le
  unfold adj
  rw [total_add,total_mul]
  simp only [Int.mul_assoc 2,total_mul]
  simp only [show ∀ v, (key G v).t = into B (high G) v from Initial34.ht G,miss]
  exact Int.le_refl _

theorem bare_bound (f : Facts G) (l : Lower) (tables : ShortTables)
    (stop : NoSigning G) (sz : supportSize G ≤ 33) (e : exc (J G) ≤ 30)
    (L : Links G r) (profile : LocalProfile G r) (b : Passed c a p)
    (top : Selection.width G ≤ p.top) :
    sumV (atBare c G) ≤ 435 * (c.f.bare : Int) +
      sumV (fun x => adj p (key G x) (degree G x) (Selection.r G x)) := by
  let B := Selection.bareNet G
  have ub := sum_ends (Q := B) (fun x v => net p c (key G x) (key G v)) c.f.bare
    (fun v => Nat.le_trans (degree_mono (G := B) (H := G) (fun _ _ h => h.1) v)
      (degree_le f.free f.cap v))
    (fun x v h => b.pair _ (listed f.free f.cap profile x).1
      _ (listed f.free f.cap profile v).1 (bare_compatible h))
  have eq (x : V) :
      sumV (fun v => keep (B.adj x v) (net p c (key G x) (key G v))) =
      atBare c G x - neighbours B (fun v => charge p (key G x) (key G v)) x := by
    unfold atBare neighbours
    rw [← total_sub]
    apply total_congr
    intro v
    by_cases h : Reduction.Bare G x v <;> simp [keep,B,Selection.bareNet,h,net]
  rw [total_congr eq,total_sub] at ub
  unfold B at ub
  have := income f l tables stop sz e L profile b top
  omega

end
end Erdos151.Order67.Master.CutPrice
