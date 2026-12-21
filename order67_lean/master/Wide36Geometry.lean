import order67_lean.master.FrontUse36
import order67_lean.master.Wide36Bill
import order67_lean.master.Five36Geometry

/-! Geometry for excess 22. Here at most three exterior vertices
can carry marked edges. No such vertex has marked degree eight. -/
namespace Erdos151.Order67.Master.Wide36
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
open Small35 (low lows)
local notation "sumV" => Exterior41.total
variable {G : Host} {ia m : Nat}

def core (G : Host) (v : V) : Prop := degree G v ≠ Reduction.bareDegree G v
def mixed (G : Host) (v : V) : Prop := high G v ∧ core G v

structure Data (G : Host) (ia m : Nat) : Prop where
  hi : Reduction.highCount G = 36
  size : supportSize G + ia = 31
  level : exc (J G) = 22
  markedSum : 8*(31-(ia:Int))+30 ≤ sumV (fun v => keep (active G v) (degree (marked G) v:Int))
  inactive : count (Selection.inactive G) = ia
  countM : count (mixed G) = m
  countC : count (core G) = 31+m
  on : ∀ v, Reduction.bareDegree G v + 8 ≤ degree G v ↔ active G v
  light : sumV (fun v => keep (core G v) (Small35.weight G v)) ≤ 528+21*(m:Int)-ia
  bottom : 0 ≤ Selection.width G
  top : Selection.width G ≤ 1464

theorem positive (k : K4Free G) (cap : Cap G) (done : Complete G) (v) (h : ¬ high G v) :
    core G v := by
  have := degree_ge k cap done v
  unfold high at h
  unfold core
  omega

theorem mark (k : K4Free G) (stop : NoSigning G) (v) (h : core G v) :
    5 ≤ degree (marked G) v := by
  apply Nat.le_of_not_gt
  intro u
  exact h (heavy_pure k stop (by omega))

theorem support_core (G : Host) (v : V) : core G v ↔ support (marked G) v := by
  refine Iff.trans ?_ WitnessCore.support_iff_degree_pos.symm
  have := degree_split G v
  unfold core
  omega

theorem geometry (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (hi : Reduction.highCount G = 36) (sz : supportSize G + ia = 31)
    (cnt : count (exposed G) = ia+m) (n : ia+m = 2 ∨ ia+m = 3)
    (level : exc (J G) = 22) (many : 8 ≤ crossing G) (db : debt G ≤ 32) :
    Data G ia m := by
  have k := f.free
  have cap := f.cap
  have gap := crossing_identity k
  have fullBound := full_le_debt k cap
  have act (v) (a : active G v) : ¬ high G v :=
    Nat.not_lt_of_ge (WitnessCore.active_low k cap a)
  have iaCount : count (Selection.inactive G) = ia := by
    have := Across.inactive_count k cap
    omega
  have exp (v) : exposed G v ↔ Selection.inactive G v ∨ mixed G v := by
    rw [exposed,← support_core]
    by_cases h : high G v
    · have off : ¬ active G v := fun a => act v a h
      simp [Selection.inactive,mixed,h,off]
    simp [Selection.inactive,mixed,h,positive k cap done v h]
  have mx : count (mixed G) = m := by
    have add : count (exposed G) = count (Selection.inactive G) + count (mixed G) :=
      Nat.le_antisymm (count_cover_le fun x => (exp x).mp)
        (count_disjoint_le (fun x h => (exp x).mpr (.inl h)) (fun x h => (exp x).mpr (.inr h))
          (fun _ p q => p.2 q.1))
    omega
  have coreCount : count (core G) = 31+m := by
    have size : count (lows G) + count (high G) = 67 := by
      refine Eq.trans ?_ (count_all 67)
      refine Nat.le_antisymm (count_disjoint_le (fun _ _ => trivial) (fun _ _ => trivial)
        (fun _ a h => a h)) (count_cover_le fun x _ => (Classical.em (high G x)).symm)
    have split : count (core G) = count (lows G) + count (mixed G) := by
      refine Nat.le_antisymm (count_cover_le ?_) (count_disjoint_le (positive k cap done)
        (fun _ h => h.2) (fun _ a h => a h.1))
      intro x h
      by_cases u : high G x
      · exact .inr ⟨u,h⟩
      exact .inl u
    change count (high G) = 36 at hi
    omega
  have marks : 8*(31-(ia:Int))+30 ≤ sumV (fun v => keep (active G v) (degree (marked G) v:Int)) := by
    have eq : full G + (supportSize G:Int)*8 =
        sumV (fun v => keep (active G v) (degree (marked G) v:Int)) := by
      unfold full supportSize
      rw [← total_keep,← total_add]
      apply total_congr
      intro v
      unfold keep
      split <;> omega
    omega
  have ext (v) (a : exposed G v) : degree (marked G) v ≤ 7 := by
    have c : sumV (fun u => keep (exposed G u) (Selection.a G u : Int)) = crossing G := by
      rw [crossing_eq,mass_symm]
      apply total_congr
      intro u
      by_cases b : active G u
      · simp [exposed,complement,b,keep]
      by_cases b' : support (marked G) u
      · simp [Selection.a,exposed,complement,b,b',keep]
      have z : into (marked G) (active G) u = 0 := count_empty fun y hy => b' ⟨y,hy.2⟩
      simp [exposed,complement,b,b',keep,z]
    have d := (exposedTuran36 k cap stop done hi).2
    have low : 5*(count (exposed G):Int) + (degree (marked G) v:Int) - 5 +
        sumV (fun u => keep (exposed G u) ((Selection.a G u : Int) - degree (marked G) u)) ≤
        crossing G := by
      have one : sumV (fun u => keep (u=v) ((degree (marked G) v:Int)-5)) =
          (degree (marked G) v:Int)-5 := by rw [total_keep,count_singleton];simp
      rw [Int.add_sub_assoc,← one,← c,← indicator,← total_mul,← total_add,← total_add]
      apply Exterior41.total_le
      intro u
      by_cases z : u = v
      · subst u
        simp only [keep,if_pos a,if_true]
        omega
      by_cases x : exposed G u
      · have := mark k stop u ((support_core G u).mpr x.2)
        simp only [keep,if_pos x,if_neg z]
        omega
      simp [keep,x,z]
    rw [cnt] at low d
    rcases n with b|b <;> rw [b] at low d <;> omega
  have activeIff (v) : Reduction.bareDegree G v + 8 ≤ degree G v ↔ active G v := by
    have := degree_split G v
    constructor
    · intro a
      apply Classical.byContradiction
      intro off
      have := ext v ⟨off,WitnessCore.support_iff_degree_pos.mpr (by omega)⟩
      omega
    intro h
    have := cross_le k h
    omega
  have light : sumV (fun v => keep (core G v) (Small35.weight G v)) ≤ 528 + 21*(m:Int)-ia := by
    have le : sumV (fun v => keep (core G v) (Small35.weight G v)) +
          sumV (fun v => keep (active G v) (degree (marked G) v:Int)) ≤
        (supportSize G:Int)*26 + (count (Selection.inactive G):Int)*17 + (count (mixed G):Int)*21 := by
      unfold supportSize
      rw [← total_keep,← total_keep,← total_keep,← total_add,← total_add,← total_add]
      apply Exterior41.total_le
      intro v
      have := degree_split G v
      have := degree_le k cap v
      unfold Small35.weight
      by_cases b : active G v
      · have off := act v b
        have on := positive k cap done v off
        simp only [keep,if_pos b,if_pos on,Selection.inactive,mixed,off,false_and,if_false]
        omega
      by_cases h : high G v
      · by_cases p : core G v
        · have := mark k stop v p
          simp [keep,b,h,p,mixed,Selection.inactive]
          omega
        simp [keep,b,mixed,Selection.inactive,h,p]
      have on := positive k cap done v h
      have := ext v ((exp v).mpr (.inl ⟨b,h⟩))
      have : ¬ 6 ≤ Reduction.bareDegree G v := h
      simp only [keep,b,h,mixed,Selection.inactive,on,not_false_eq_true,false_and,and_self,if_true,if_false]
      omega
    omega
  refine ⟨hi,sz,level,marks,iaCount,mx,coreCount,activeIff,light,?_,?_⟩
  · rw [← total_zero]
    apply Exterior41.total_le
    intro v
    omega
  have le : Selection.width G ≤ sumV (fun v => keep (core G v) (Small35.weight G v)) +
      (count (high G):Int)*26 - (count (mixed G):Int)*26 := by
    rw [← total_keep,← total_keep,← total_add,← total_sub]
    apply Exterior41.total_le
    intro v
    have := degree_le k cap v
    have := degree_split G v
    by_cases b : high G v
    · by_cases h : core G v <;> simp [keep,mixed,Small35.weight,h,b]
      omega
    simp [keep,mixed,Small35.weight,b,positive k cap done v b]
  change count (high G) = 36 at hi
  omega

end Erdos151.Order67.Master.Wide36
