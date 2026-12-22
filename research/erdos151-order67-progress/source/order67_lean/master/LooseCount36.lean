import order67_lean.master.LooseHits36

/-! An anchor can be used by no more than its high neighbours.
For a one-contact zero, two other zeros in the same triangle use
at least two units each, and have at most one high neighbour. -/
namespace Erdos151.Order67.Master.Spend36.Loose
open Reduction Exterior41 LowerPrices Busy35
open LowerPrices.Pure (zeros)
open scoped Classical
open private zero_adj zero_pair from order67_lean.master.PureTwelve
open private Pure.bare_rev from order67_lean.lowerprices.Pure
variable {G : Host} {v i x : V}

private theorem sparse (f : Facts G) (p : Exterior G) (done : Complete G)
    (full : ∀ v, active G v → degree G v = 13) (j : jobs G v x)
    (one : highBare G v = 1) (hi : zeros G x i) (ne : i ≠ v) :
    (marked G).adj v i ∧ 2 ≤ excess G v i ∧ highBare G i ≤ 1 := by
  obtain ⟨three,all⟩ := j.2.2.2 one
  have third : ∃ w, zeros G x w ∧ w ≠ v ∧ w ≠ i := by
    by_contra none
    have le : noContact G x ≤ count (fun w => w = v) + count (fun w => w = i) := by
      apply count_cover_le
      intro w hw
      by_cases a : w = v
      · exact .inl a
      exact .inr (Classical.byContradiction fun b => none ⟨w,hw,a,b⟩)
    rw [count_singleton,count_singleton] at le
    omega
  obtain ⟨w,hw,wv,wi⟩ := third
  have e : Reduction.Tri G v i w :=
    ⟨zero_adj f.cap j.1 j.2.1 hi ne.symm,zero_adj f.cap j.1 hi hw wi.symm,
      zero_adj f.cap j.1 hw j.2.1 wv⟩
  obtain ⟨_,q,xq,qv,qi⟩ := zero_pair f.cap j.1 j.2.1 hi ne.symm (fun b => b.2 e.mark.2)
  have two : count (fun z => z = w) + count (fun z => z = q) ≤ into G (G.adj v) i :=
    count_disjoint_le (fun _ h => h.symm ▸ And.intro (G.symm e.2.2) e.2.1)
      (fun _ h => h.symm ▸ And.intro (G.symm qv) (G.symm qi))
      (fun _ h k => hw.2.1 (h.symm.trans k ▸ xq.1))
  rw [count_singleton,count_singleton] at two
  have d := full i (active_zero f p done j.1 hi)
  have small := range f p d (all i hi)
  refine ⟨e.mark,?_,all i hi⟩
  unfold excess loss
  omega

private theorem column (f : Facts G) (p : Exterior G) (done : Complete G)
    (full : ∀ v, active G v → degree G v = 13)
    (j : jobs G v x) (i : V) :
    Exterior41.total (fun y => paid G v y i) +
      keep (highBare G v = 1 ∧ zeros G x i ∧ i ≠ v) 8 ≤
      5 * keep ((marked G).adj v i) (excess G v i) := by
  unfold paid
  rw [total_keep]
  have sub : count (fun y => jobs G v y ∧ anchors G y v i) ≤ highBare G i :=
    count_mono fun y e => ⟨Pure.bare_rev e.2.1,by
      have := e.1.1
      omega⟩
  change (count (fun y => jobs G v y ∧ anchors G y v i) : Int) * excess G v i +
    keep (highBare G v = 1 ∧ zeros G x i ∧ i ≠ v) 8 ≤
      5 * keep ((marked G).adj v i) (excess G v i)
  by_cases hit : highBare G v = 1 ∧ zeros G x i ∧ i ≠ v
  · obtain ⟨ed,lo,hi⟩ := sparse f p done full j hit.1 hit.2.1 hit.2.2
    have lim := Int.mul_le_mul_of_nonneg_right (show
      (count (fun y => jobs G v y ∧ anchors G y v i) : Int) ≤ 1 by omega)
      (show 0 ≤ excess G v i by omega)
    rw [keep,if_pos hit,keep,if_pos ed]
    omega
  rw [keep,if_neg hit,Int.add_zero]
  by_cases m : (marked G).adj v i
  · have := WitnessCore.active_low f.free f.cap (positive p m)
    have := highBare_le G i
    rw [keep,if_pos m]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (nonneg f p m)
  have z : count (fun y => jobs G v y ∧ anchors G y v i) = 0 :=
    count_empty fun _ h => m (marked_anchor h.1.2.1 i h.2)
  simp [keep,m,z]

theorem bound (f : Facts G) (p : Exterior G) (done : Complete G)
    (full : ∀ v, active G v → degree G v = 13) (v : V) (s : highBare G v ≤ 1) :
    count (jobs G v) ≤ if highBare G v = 0 then 9 else 14 := by
  by_cases has : ∃ x, jobs G v x
  case neg =>
    rw [count_empty (fun _ h => has ⟨_,h⟩)]
    exact Nat.zero_le _
  obtain ⟨x,j⟩ := has
  have d := full v (active_zero f p done j.1 j.2.1)
  have b := budget f d
  have small := range f p d s
  have a := highBare_le G v
  have fuel := fuel_nonnegative G v
  have r := Exterior41.total_le (row f p done v)
  rw [total_keep,total_add,total_mul,transpose] at r
  change _ ≤ _ + 2 * Pay.fuel G v at r
  have c := Exterior41.total_le (column f p done full j)
  rw [total_add,total_keep,total_mul] at c
  change Exterior41.total (fun y => Exterior41.total (fun x => paid G v x y)) +
    (count (fun i => highBare G v = 1 ∧ zeros G x i ∧ i ≠ v) : Int) * 8 ≤
    5 * neighbours (marked G) (excess G v) v at c
  by_contra bad
  have pos : 0 ≤ 5 - internal G v := by unfold internal; omega
  unfold internal at r
  unfold internal at b
  by_cases h : highBare G v = 0
  · rw [if_pos h] at bad
    have m := Int.mul_le_mul_of_nonneg_right (show (10 : Int) ≤ count (jobs G v) by omega) pos
    unfold internal at m
    omega
  rw [if_neg h] at bad
  have one : highBare G v = 1 := by omega
  have m := Int.mul_le_mul_of_nonneg_right (show (15 : Int) ≤ count (jobs G v) by omega) pos
  unfold internal at m
  have z : noContact G x ≤ count (fun i => highBare G v = 1 ∧ zeros G x i ∧ i ≠ v) +
      count (fun i => i = v) := by
    apply count_cover_le
    intro i hi
    by_cases eq : i = v
    · exact .inr eq
    exact .inl ⟨one,hi,eq⟩
  rw [count_singleton] at z
  have := (j.2.2.2 one).1
  omega

end Erdos151.Order67.Master.Spend36.Loose
