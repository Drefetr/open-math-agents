import order67_lean.master.Frontier35
import order67_lean.master.SecWidth


/-! Weighted contact prices using the width floor for 36 highs. -/
namespace Erdos151.Order67.Master.Across
open Reduction Exterior41 Lower33 LowerPrices
open scoped Classical
open private sec_local_fee from order67_lean.master.SecWidth
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

variable {G : Host} {r : V → Nat}

theorem width36_paid (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (h : Reduction.highCount G = 36)
    (paid : 87 * 1336 ≤ wScore G r (loss32 (exc (J G)) (debt G))) :
    83358 + 3 * (446 + 8 * debt G - loss32 (exc (J G)) (debt G)) ≤
      63 * Selection.width G := by
  have bound : width3 G r ≤ 3 * Selection.width G := by
    unfold width3 Selection.width
    rw [← total_mul]
    apply total_le
    intro v
    simp only [LowerPrices.width]
    split <;> split <;> omega
  have fee : Exterior41.total (fun v =>
      8*((degree G v:Int) + Reduction.bareDegree G v - 18 - keep (high G v) 3 +
        keep (active G v) (5 - (Reduction.bareDegree G v:Int)))) ≤
      Exterior41.total (fun v => fee28 (Reduction.bareDegree G v)) := by
    apply total_le
    intro v
    have dc := degree_le k cap v
    have sp := degree_split G v
    have pure : Reduction.bareDegree G v ≤ 8 ∨ degree G v = Reduction.bareDegree G v := by
      by_cases t : Reduction.bareDegree G v ≤ 8
      · exact Or.inl t
      · exact Or.inr (heavy_pure k stop (by omega))
    have lf := sec_local_fee (degree G v) (Reduction.bareDegree G v) dc (by omega) pure
    unfold keep high
    by_cases a : active G v
    · have low := WitnessCore.active_low k cap a
      simp only [if_pos a]
      split at lf <;> split <;> omega
    · simp only [if_neg a]
      split at lf <;> split <;> omega
  have fixed : Exterior41.total (fun _ => (18:Int)) = 67*18 := by
    simpa [keep,count_all] using total_keep (fun _ => True) 18
  change count (high G) = 36 at h
  rw [total_mul,total_add,total_sub,total_sub,fixed,total_keep,h,← debt_eq] at fee
  unfold wScore at paid
  unfold Selection.width at *
  omega

end Erdos151.Order67.Master.Across

namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices Across
open scoped Classical

local notation "sumV" => Exterior41.total
open private exact_pure from order67_lean.master.SecRows

theorem sum_boost36 {G : Host} (k : K4Free G) (cap : Cap G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (top : supportSize G ≤ 37) {r : V → Nat} (L : Links G r)
    (fees : ∀ n, ComparisonFloors.Floor 12 n (ComparisonFloors.val Selection32.reduced12 n))
    {H : Nat} (sz : Reduction.highCount G = H) (z : AcrossRates)
    (hi : exc (J G) ≤ z.top ∧ z.top ≤ 32) (width : 1322 ≤ Selection.width G) :
    0 ≤ sumV (fun v => baseSec H z.top (key G v) (degree G v)
      (Selection.r G v) (Selection.a G v) 1322) +
      sumV (fun v => sumV (fun w => keep (Reduction.Bare G v w) (mixedEdge (key G v) (key G w)))) := by
  apply Int.le_trans (exact_pure k cap tables fl ex top L fees sz z hi)
  apply Int.add_le_add_right
  apply Exterior41.total_le
  intro v
  unfold baseSec
  split
  · split <;> omega
  exact Int.le_refl _

def boost36Bill (c : Book) (z : AcrossRates) (q : Nat) (p : Key) (d k r a : Nat) : Int :=
  acrossBill c z p d k r a + (q : Int) * baseSec c.H z.top p d r a 1322

def frontier36Bill (c : Book) (z : AcrossRates) (s : FrontRates)
    (p : Key) (d k r a : Nat) : Int :=
  boost36Bill c z s.q p d k r a + exteriorCharge s p d a

def frontier36Test (c : Book) (a : AcrossRates) (cst : FrontRates) (p : Key) : Bool :=
  test (loose c) p &&
  (groups.all fun y => decide (compatible p y = true →
    bareEnd c p y + bareEnd c y p + (cst.q : Int) * (mixedEdge p y + mixedEdge y p) ≤ c.f.bare)) &&
  (variants p).all (fun dk =>
    !decide (occurs p dk.1 dk.2) ||
      (List.range (p.b-p.t+1)).all (fun u =>
        (List.range (dk.1-p.b+1)).all fun y => decide
        (6 ≤ dk.1 → (p.a = true → 8 ≤ y) → (p.b = 13 → p.b-p.t ≤ 4) →
          (p.b-p.t-u + (if p.a = false ∧ p.high = false then 1 else 0) ≤ a.lim) →
          vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 +
          frontier36Bill c a cst p dk.1 dk.2 u y ≤ c.f.vertex)))

structure Frontier36Checked (c : Book) (a : AcrossRates) (cst : FrontRates) : Prop where
  checks : Checked (loose c)
  pair : ∀ p ∈ groups, ∀ y ∈ groups, compatible p y = true →
    bareEnd c p y + bareEnd c y p + (cst.q : Int) * (mixedEdge p y + mixedEdge y p) ≤ c.f.bare
  vertex : ∀ p ∈ groups, ∀ dk ∈ variants p, occurs p dk.1 dk.2 → ∀ u y, u ≤ p.b-p.t →
    y ≤ dk.1-p.b → 6 ≤ dk.1 → (p.a = true → 8 ≤ y) → (p.b = 13 → p.b-p.t ≤ 4) →
          (p.b-p.t-u + (if p.a = false ∧ p.high = false then 1 else 0) ≤ a.lim) →
    vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 + frontier36Bill c a cst p dk.1 dk.2 u y ≤ c.f.vertex

theorem frontier36_of_test {c : Book} {a : AcrossRates} {cst : FrontRates}
    (h : groups.all (frontier36Test c a cst) = true) : Frontier36Checked c a cst := by
  simp only [frontier36Test,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,decide_eq_true_eq,List.mem_range] at h
  refine ⟨checked (List.all_eq_true.mpr (fun p hp => (h p hp).1.1)),fun p hp => (h p hp).1.2,?_⟩
  intro p hp dk hd cond u y hu hy
  exact ((h p hp).2 dk hd).resolve_left (fun x => x cond) u (by omega) y (by omega)

end Erdos151.Order67.Master
