import order67_lean.master.Spend34
import order67_lean.master.PriceRoot33

/-! On the unmixed part of Trial all marked edges are internal. The
omission bonus in the 33-high argument is unnecessary for these prices. -/
namespace Erdos151.Order67.Master.Spend34
open Reduction Exterior41 Lower33 LowerPrices
open private qfee from order67_lean.master.PriceRoot33
variable {G : Host}

def remaining (e w : Int) : Prop :=
  (w - e) % 4 = 0 ∧ ((e = 18 ∧ 1354 ≤ w ∧ w ≤ 1382) ∨
    (e = 20 ∧ 1360 ≤ w ∧ w ≤ 1376) ∨ (e = 22 ∧ 1366 ≤ w ∧ w ≤ 1374))

def levels (e d u : Int) : Prop :=
  (e = 18 ∧ 18 ≤ d ∧ d ≤ 21 ∧ u ≤ 1386) ∨
  (e = 20 ∧ 20 ≤ d ∧ d ≤ 22 ∧ u ≤ 1380) ∨
  (e = 22 ∧ d = 22 ∧ u ≤ 1378)

instance (e d u : Int) : Decidable (levels e d u) := by unfold levels; infer_instance

theorem levels_of_cell (hp : cell G ∈ Prices34.points) (c : crossing G = 0) :
    levels (exc (J G)) (debt G) (cell G).width := by
  have scan : Prices34.points.all (fun p => decide (p.c = 0 → levels p.e p.d p.width)) = true :=
    by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp scan _ hp)) c

theorem exterior (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (sz : supportSize G = 33) (hp : cell G ∈ Prices34.points)
    (c : crossing G = 0) : Exterior G := by
  have lev := levels_of_cell hp c
  unfold levels at lev
  have p := pure_cut f.free f.cap stop (by omega)
  exact ⟨sz,p,c,(pure_partition f.free f.cap done p).2.2⟩

theorem root (a : Local) (l : Lower) (f : Facts G) (p : Exterior G)
    (hi : exc (J G) ≤ 22) : PurePrices.RootBound G false := by
  intro v hv
  have off : ¬ active G v := fun h => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap h) hv
  have sz := p.size
  have cost := pure_charge f (by omega) (by omega) a.paths l.nine l.ten (p.pure v off)
  simp only [minimum12,Nat.sub_zero,show 66 - degree G v - 1 = 65 - degree G v by omega] at cost
  unfold PurePrices.fee
  by_cases hit : Selection.r G v = 0
  · rw [if_pos hit] at cost ⊢
    omega
  rw [if_neg hit] at cost ⊢
  exact cost

private theorem loss_at {e d u : Int} (t : levels e d u) : loss32 e d = 546 := by
  rcases t with ⟨rfl,_,_,_⟩ | ⟨rfl,_,_,_⟩ | ⟨rfl,rfl,_⟩
  · have choices : d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> decide +kernel
  · have choices : d = 20 ∨ d = 21 ∨ d = 22 := by omega
    rcases choices with rfl|rfl|rfl <;> decide +kernel
  decide +kernel

theorem width_floor (f : Facts G) (stop : NoSigning G) (p : Exterior G)
    (hi : levels (exc (J G)) (debt G) (cell G).width)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    1340 ≤ Selection.width G := by
  have loss := loss_at hi
  unfold levels at hi
  have size := p.size
  have bill := fee_bound f stop (by omega) (by omega) nine ten
  rw [loss] at bill
  have flat : Exterior41.total (fun _ => 138) = 9246 := by decide +kernel
  have l : 7 * Selection.width G + 7 * twice (marked G) ≤
      9246 + 44 * (supportSize G : Int) + Exterior41.total (fun v => fee28 (Reduction.bareDegree G v)) := by
    unfold Selection.width supportSize
    rw [← sum_degree,← flat,← indicator]
    simp only [← total_mul,← total_add]
    apply Exterior41.total_le
    intro v
    have := degree_le f.free f.cap v
    have := degree_split G v
    have := qfee (Reduction.bareDegree G v) (by omega)
    by_cases a : active G v
    · rw [keep,if_pos a]
      have : 0 ≤ fee28 (Reduction.bareDegree G v) := by
        have u := WitnessCore.active_low f.free f.cap a
        have t : (List.range 6).all (fun i => decide (0 ≤ fee28 i)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp t _ (List.mem_range.mpr (by omega)))
      omega
    rw [keep,if_neg a]
    have := p.pure v a
    omega
  have marked_count := marked_cut_size f.free stop (by rw [p.noCross]; decide)
  have := p.noCross
  omega

end Erdos151.Order67.Master.Spend34
