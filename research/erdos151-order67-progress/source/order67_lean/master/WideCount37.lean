import order67_lean.master.WideHits37
import order67_lean.master.WideFee37

/-! Incidence bounds on repeated zero occurrences. At thresholds ten
and eleven, surplus link incidences pay for each unsaturated row. -/
namespace Erdos151.Order67.Master.PureSide.Wide
open Reduction Exterior41 LowerPrices Busy35
open Loose (budget fuel_nonnegative nonneg)
open scoped Classical
open private Pure.bare_rev from order67_lean.lowerprices.Pure
variable {G : Host} {v i x : V}

private theorem column (f : Facts G) (p : Partition G)
    (sharp : ∀ {v i}, (marked G).adj v i →
      into G (G.adj v) i + Reduction.bareDegree G i ≤ 9)
    (n : Nat) (v i : V) :
    Exterior41.total (fun y => paid G n v y i) ≤
      5 * keep ((marked G).adj v i) (Loose.excess G v i) := by
  unfold paid
  rw [total_keep]
  let S := fun y => jobs G n v y ∧ anchors G y v i
  have sub : count S ≤ highBare G i :=
    count_mono fun y e => ⟨Pure.bare_rev e.2.1,by
      have := e.1.1
      omega⟩
  change (count S:Int) * reward G v i ≤ 5 * keep ((marked G).adj v i) (Loose.excess G v i)
  by_cases m : (marked G).adj v i
  · have := WitnessCore.active_low f.free f.cap (positive p m)
    have := highBare_le G i
    rw [keep,if_pos m,reward]
    split
    · have s := sharp m
      have t := degree_le f.free f.cap i
      have le : (4:Int) ≤ Loose.excess G v i := by unfold Loose.excess loss; omega
      apply Int.le_trans (Int.mul_le_mul_of_nonneg_right
        (show (count S:Int) ≤ 4 by omega) (by omega))
      omega
    rw [Int.add_zero]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (nonneg f p m)
  have z : count S = 0 := count_empty fun _ h => m (marked_anchor h.1.2.1 i h.2)
  simp [keep,m,z]

private theorem allowance (f : Facts G) (p : Partition G) (done : Complete G)
    (sharp : ∀ {v i}, (marked G).adj v i →
      into G (G.adj v) i + Reduction.bareDegree G i ≤ 9)
    (n : Nat) (hn : 10 ≤ n) (v : V)
    (d : degree G v = 13) (low : highBare G v ≤ 1) :
    count (jobs G n v) ≤ if highBare G v = 0 then 7 else 15 := by
  have b := budget f (v := v) (Or.inl d)
  rw [if_pos d] at b
  have fuel := fuel_nonnegative G v
  have r := Exterior41.total_le (row f p done sharp n hn v)
  rw [total_keep,total_add,total_mul,transpose] at r
  change _ ≤ _ + 4 * Pay.fuel G v at r
  have c := Exterior41.total_le (column f p sharp n v)
  rw [total_mul] at c
  change Exterior41.total (fun y => Exterior41.total (fun x => paid G n v x y)) ≤
    5 * neighbours (marked G) (Loose.excess G v) v at c
  have pos : 0 ≤ neighbours (marked G) (Loose.excess G v) v := by
    unfold neighbours
    rw [← Exterior41.total_zero]
    apply Exterior41.total_le
    intro y
    unfold keep
    split
    · exact nonneg f p ‹_›
    exact Int.le_refl _
  have lo : 0 ≤ internal G v := by unfold internal; have := highBare_le G v; omega
  split
  · by_contra bad
    have m := Int.mul_le_mul_of_nonneg_right (show (8 : Int) ≤ count (jobs G n v) by omega)
      (show 0 ≤ 6-2*internal G v by omega)
    omega
  by_contra bad
  have m := Int.mul_le_mul_of_nonneg_right (show (16 : Int) ≤ count (jobs G n v) by omega)
    (show 0 ≤ 6-2*internal G v by omega)
  omega

theorem count_jobs (f : Facts G) (p : Partition G) (done : Complete G) (stop : NoSigning G)
    (deg : ∀ v, active G v → degree G v = 13)
    (sharp : ∀ {v i}, (marked G).adj v i →
      into G (G.adj v) i + Reduction.bareDegree G i ≤ 9)
    (v : V) (n : Nat) (hn : n = 10 ∨ n = 11 ∨ n = 12) :
    count (jobs G n v) ≤ supply n (highBare G v) := by
  by_cases has : ∃ x, jobs G n v x
  case neg =>
    rw [count_empty (fun i h => has ⟨i,h⟩)]
    exact Nat.zero_le _
  obtain ⟨x,hx,hv,ne⟩ := has
  have d := deg v (active_zero f p done hx hv)
  have := signed f done p hx hv
  by_cases e : n + highBare G v ≤ 11
  · have bound := allowance f p done sharp n (by omega) v d (by omega)
    unfold supply
    split at bound <;> split_ifs <;> omega
  have sub : count (jobs G n v) ≤ count (fun y => Reduction.bareDegree G y = 12 ∧
      Pure.zeros G y v ∧ highBare G v + count (Conflict37.doubles G y) + noContact G y + 1 = degree G v) := by
    apply count_mono
    rintro y ⟨hy,t,ny⟩
    have := signed f done p hy t
    exact ⟨hy,t,by omega⟩
  have := sat f done stop p v
  unfold supply
  split_ifs <;> omega

end Erdos151.Order67.Master.PureSide.Wide
