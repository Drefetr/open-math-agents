import order67_lean.master.MixedSh
import order67_lean.master.Conflict37
import order67_lean.master.BusyCheck37

/-! Count the low outsiders with zero and one contacts. Separate
the singleton users according to the class of their unique anchor. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices
open scoped Classical
open private Pure.single Pure.single_bound Pure.anchor Pure.marked_zero Pure.bare_rev
  from order67_lean.lowerprices.Pure
variable {G : Host} {x : V}

private theorem point (G : Host) (x u : V) :
    2 * keep (Pay.lowOut G x u) 1 ≤
    2 * keep (Pure.zeros G x u) 1 + keep (singles G x u) 1 +
      keep (Pay.lowOut G x u) (Pay.B G x u : Int) := by
  by_cases low : Pay.lowOut G x u
  · by_cases z : Pay.B G x u = 0
    · have hz : Pure.zeros G x u := by
        refine ⟨low.1.1,low.1.2,?_⟩
        rintro ⟨i,h,k⟩
        have pos : count (fun y => y = i) ≤ Pay.B G x u :=
          count_mono fun y t => t.symm ▸ And.intro h.1 (Pure.bare_rev k)
        rw [count_singleton] at pos
        omega
      simp [keep,low,hz,singles,z]
    simp [keep,low,singles]
    split_ifs <;> omega
  simp [keep,low,singles]
  split_ifs <;> omega

theorem pin (h : Reduction.highCount G = 37) (pure : degree G x = Reduction.bareDegree G x)
    (hi : high G x) :
    2 * (30 - ((Reduction.bareDegree G x:Int)-highBare G x)) ≤
      2*(noContact G x:Int) + count (singles G x) +
      neighbours (Selection.bareNet G)
        (fun y => (Reduction.bareDegree G y:Int)-highBare G y) x := by
  have bound := Exterior41.total_le (point G x)
  rw [total_mul,total_add,total_add,total_mul,indicator,indicator,indicator,
    ← Pay.clipBare_eq] at bound
  rw [Pay.lowOut_eq,h,pure,Pure.marked_zero pure,keep,if_neg (not_not.mpr hi),
    show Pay.highBare G x = highBare G x from rfl] at bound
  have clip : Pay.clipBare G x = neighbours (Selection.bareNet G)
      (fun y => (Reduction.bareDegree G y:Int)-highBare G y) x := by
    rw [pure_neighbours pure]
    apply Exterior41.total_congr
    intro y
    simp [keep,hi,show Pay.highBare G y = highBare G y from rfl]
  rw [clip] at bound
  change _ ≤ 2 * (count (Pure.zeros G x) : Int) + _ + _
  omega

private theorem users (u : V) (s : singles G x u) :
    ∃ y, G.adj x y ∧ Reduction.Bare G u y := by
  by_contra miss
  have z : Pay.B G x u = 0 := count_empty fun y h => miss ⟨y,h⟩
  have := s.2
  omega

theorem port (cap : Cap G) (pure : degree G x = Reduction.bareDegree G x) :
    (j G x:Int) ≤ neighbours (Selection.bareNet G) (fun y => keep (¬ high G y)
      (min (14-(Reduction.bareDegree G x:Int)) ((Reduction.bareDegree G y:Int)-highBare G y))) x ∧
    (count (singles G x):Int) - j G x ≤
      (14-(Reduction.bareDegree G x:Int)) * highBare G x := by
  let lo : Set67 := fun u => singles G x u ∧ ∃ y, Reduction.Bare G x y ∧ ¬ high G y ∧ Reduction.Bare G u y
  let cross (q : Prop) (y : V) := Reduction.Bare G x y ∧ (q ↔ ¬ high G y)
  let tag (q : Prop) (u y : V) := cross q y ∧ Pure.single G x y u
  have pay (q : Prop) (u : V) : keep (singles G x u ∧ (q ↔ lo u)) 1 ≤
      Exterior41.total (fun y => keep (tag q u y) 1) := by
    rw [indicator]
    unfold keep
    split
    · next c =>
      obtain ⟨y,e,a,b⟩ : ∃ y, Reduction.Bare G x y ∧ (q ↔ ¬ high G y) ∧ Reduction.Bare G u y := by
        by_cases l : lo u
        · obtain ⟨y,e,t,b⟩ := l.2
          exact ⟨y,e,iff_of_true (c.2.mpr l) t,b⟩
        obtain ⟨y,t,b⟩ := users u c.1
        have e := Pure.anchor pure t
        exact ⟨y,e,iff_of_false (mt c.2.mp l) (fun n => l ⟨c.1,y,e,n,b⟩),b⟩
      have m : tag q u y := ⟨⟨e,a⟩,c.1.1,c.1.2,e.1,b⟩
      have lb : count (fun i => i = y) ≤ count (tag q u) := count_mono fun _ eq => eq.symm ▸ m
      rw [count_singleton] at lb
      omega
    omega
  have total (q : Prop) : (count (fun u => singles G x u ∧ (q ↔ lo u)):Int) ≤
      Exterior41.total (fun y => keep (cross q y) (min (14-(Reduction.bareDegree G x:Int))
        ((Reduction.bareDegree G y:Int)-highBare G y))) := by
    have h := Exterior41.total_le (pay q)
    rw [indicator,transpose] at h
    apply Int.le_trans h
    apply Exterior41.total_le
    intro y
    by_cases t : cross q y
    · simp only [tag,t,true_and,indicator]
      rw [keep,if_pos trivial]
      obtain ⟨a,b⟩ := Pure.single_bound cap t.1
      exact le_min a b
    simp [tag,t,keep,total_zero]
  constructor
  · have h := total True
    have eq (u : V) : (singles G x u ∧ (True ↔ lo u)) ↔ lo u :=
      ⟨fun e => e.2.mp trivial,fun t => ⟨t.1,iff_of_true trivial t⟩⟩
    simp only [eq] at h
    apply Int.le_trans h
    apply Exterior41.total_le
    intro y
    change _ ≤ keep (Reduction.Bare G x y) _
    by_cases e : Reduction.Bare G x y <;> by_cases a : high G y <;> simp [cross,e,keep,a]
  have h := total False
  have sum : count (singles G x) ≤ count lo + count (fun u => singles G x u ∧ (False ↔ lo u)) := by
    apply count_cover_le
    intro u a
    by_cases t : lo u
    · exact .inl t
    exact .inr ⟨a,iff_of_false id t⟩
  have top : Exterior41.total (fun y => keep (cross False y) (min (14-(Reduction.bareDegree G x:Int))
        ((Reduction.bareDegree G y:Int)-highBare G y))) ≤
      (14-(Reduction.bareDegree G x:Int)) * highBare G x := by
    change _ ≤ _ * (count (fun i => Reduction.Bare G x i ∧ high G i) : Int)
    rw [Int.mul_comm,← total_keep]
    apply Exterior41.total_le
    intro y
    simp only [cross,false_iff,not_not]
    unfold keep
    split
    · exact min_le_left _ _
    exact Int.le_refl _
  change _ - (count lo:Int) ≤ _
  omega

end Erdos151.Order67.Master.Conflict37
