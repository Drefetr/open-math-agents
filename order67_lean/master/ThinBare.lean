import order67_lean.master.AcrossRows
import order67_lean.lowerprices.EdgeBounds

/-! Sum only the pure high comparisons. The term for all bare neighbours
of mixed high vertices is restored by the opposite endpoint of the
corresponding bare edge. Each omitted root costs at least the width bound. -/
namespace Erdos151.Order67.Master.Across
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
open private t_eq from order67_lean.master.AcrossRows
open private Erdos151.Order67.Master.across_floor_le from order67_lean.master.AcrossRows
open private sum_ends from order67_lean.lowerprices.EdgeBounds
local notation "sumV" => Exterior41.total
variable {G : Host}

def pureRoot (H top : Nat) (p : Key) (d r a : Nat) : Int :=
  ((H : Int) - 2 * p.t) * ((d : Int) + p.b) -
    if p.high then (if p.pure then acrossFloor top d (r+a) else 1320) else 0

def mixedEdge (p q : Key) : Int :=
  if p.high && !p.pure then 2 * ((if q.pure then (q.b : Int) else 13) + q.b) else 0

theorem sum_pure (k : K4Free G) (cap : Cap G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (top : supportSize G ≤ 37) {r : V → Nat} (L : Links G r)
    (fees : ∀ n, ComparisonFloors.Floor 12 n (ComparisonFloors.val Selection32.reduced12 n))
    {H : Nat} (sz : highCount G = H) (z : AcrossRates)
    (hi : exc (J G) ≤ z.top ∧ z.top ≤ 32) (floor : 1320 ≤ Selection.width G) :
    0 ≤ sumV (fun v => pureRoot H z.top (key G v) (degree G v)
      (Selection.r G v) (Selection.a G v)) +
      sumV (fun v => sumV (fun w => keep (Bare G v w) (mixedEdge (key G v) (key G w)))) := by
  let pen := fun v => if (key G v).pure then
    acrossFloor z.top (degree G v) (Selection.r G v + Selection.a G v) else 1320
  let w := fun y => (degree G y : Int) + bareDegree G y
  let cost := fun v => sumV (fun y => keep (Bare G v y) (mixedEdge (key G v) (key G y)))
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
        have b : (key G y).b = bareDegree G y := rfl
        have np := Bool.eq_false_iff.mpr pure
        change 2 * keep (Bare G v y) (w y) ≤ _
        by_cases adj : Bare G v y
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
  have eq : sumV (fun v => pureRoot H z.top (key G v) (degree G v)
      (Selection.r G v) (Selection.a G v)) =
      (H : Int) * Selection.width G -
      2 * sumV (fun v => (into (Selection.bareNet G) (high G) v : Int) * w v) -
      sumV (fun v => keep (high G v) (pen v)) := by
    unfold Selection.width
    rw [← total_mul,← total_mul,← total_sub,← total_sub]
    apply total_congr
    intro v
    simp only [pureRoot,Int.sub_mul,Int.mul_assoc,t_eq,key_high,keep,pen]
    by_cases h : 6 ≤ bareDegree G v <;> simp only [high,h,if_true,if_false] <;> rfl
  rw [eq]
  change 0 ≤ _ + sumV cost
  omega

theorem mixed_bare_bound {k : V → Nat} (h4 : K4Free G) (cap : Cap G)
    (a : LocalProfile G k) (c : Book) (rate : Nat)
    (ok : ∀ p ∈ groups, ∀ q ∈ groups, compatible p q = true →
      bareEnd c p q + bareEnd c q p + (rate:Int) * (mixedEdge p q + mixedEdge q p) ≤ c.f.bare) :
    sumV (fun v => sumV (fun y =>
      keep (Bare G v y) (bareEnd c (key G v) (key G y)))) +
    (rate:Int)*sumV (fun v => sumV (fun y =>
      keep (Bare G v y) (mixedEdge (key G v) (key G y)))) ≤ 435 * (c.f.bare:Int) := by
  let f := fun v y => bareEnd c (key G v) (key G y) +
      (rate:Int)*mixedEdge (key G v) (key G y)
  have le (v y) (adj : Bare G v y) : f v y + f y v ≤ (c.f.bare:Int) := by
    have b := ok _ (listed h4 cap a v).1 _ (listed h4 cap a y).1 (bare_compatible adj)
    rw [Int.mul_add] at b
    unfold f
    omega
  have bound := sum_ends (Q := Selection.bareNet G) f c.f.bare
    (fun v => Nat.le_trans (degree_mono (G := Selection.bareNet G) (H := G) (fun _ _ a => a.1) v) (degree_le h4 cap v)) le
  have split (P : Prop) (u v : Int) : keep P (u + (rate:Int)*v) =
      keep P u + (rate:Int)*keep P v := by
    by_cases p : P <;> simp [keep,p]
  simpa only [Selection.bareNet,f,split,total_add,total_mul] using bound

end Erdos151.Order67.Master.Across
