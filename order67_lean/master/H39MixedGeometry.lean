import order67_lean.master.Five36Geometry
import order67_lean.master.H39MixedBill
import order67_lean.master.PriceRoot33

/-! A single mixed high, retaining a variable excess allowance and
the corresponding lower bound for marked incidences on actives. -/
namespace Erdos151.Order67.Master.H39Mixed
open Reduction Exterior41 LowerPrices Lower33
open Five36 (Prices Row tags term At Split)
open scoped Classical
variable {G : Host} {P : Prices} {z : Int} {top : Nat}

structure Data (G : Host) (z : Int) (top : Nat) : Prop where
  s : Split G
  hi : Reduction.highCount G = 39
  size : supportSize G = 28
  marks : 224+z ≤ Exterior41.total (fun x => keep (active G x) (degree (marked G) x : Int))
  level : top ≤ 24
  pos : 33 ≤ z
  few : crossing G ≤ 7

theorem geometry (f : Facts G) (stop : NoSigning G) (hi : Reduction.highCount G = 39)
    (size : supportSize G = 28) (e : top ≤ 24) (pos : 33 ≤ z) (five : z ≤ exc (J G) + crossing G)
    (cut : 5 ≤ crossing G) (few : crossing G ≤ 7) (one : count (exposed G) = 1) :
    Data G z top ∧ 0 ≤ Selection.width G ∧ Selection.width G ≤ 1490 ∧ Selection.width G % 2 = 0 := by
  have part : Initial34.Partition G := by
    intro v
    constructor
    · intro n
      have := Across.inactive_count f.free f.cap
      apply Classical.byContradiction
      intro no
      have := count_lt (S := fun _ => False) (T := Selection.inactive G)
        (fun _ h => h.elim) (v := v) ⟨n,no⟩ (fun h => h)
      omega
    exact fun high a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) high
  have s : Split G := by
    refine ⟨part,?_,?_⟩
    · rw [← one]
      exact congrArg count (funext fun x => propext (and_congr (part x).symm Iff.rfl))
    intro v hv
    have := WitnessCore.support_iff_degree_pos.mp hv.2
    have := degree_split G v
    apply Nat.le_of_not_gt
    intro small
    have := heavy_pure f.free stop (show degree (marked G) v ≤ 4 by omega)
    omega
  have m := marked_cut_size f.free stop few
  have lo := f.bottom
  have := twice_edges (marked G)
  refine ⟨⟨s,hi,size,?_,e,pos,few⟩,?_,?_⟩
  · have eq : Exterior41.total (fun x => keep (active G x) (degree (marked G) x : Int)) =
        twice (marked G) - crossing G := by
      rw [← marked_exterior f.free stop few,← sum_degree,← total_sub]
      apply total_congr
      intro v
      by_cases a : active G v <;> simp [keep,a]
    omega
  · rw [← total_zero]
    exact Exterior41.total_le fun v => by omega
  have := ambient_width G
  have := twice_edges G
  have sum : Exterior41.total (fun _ => 13) = 871 := by decide +kernel
  have upper : twice G ≤ 871 := by
    rw [← sum_degree,← sum]
    exact Exterior41.total_le fun v => Int.ofNat_le.mpr (degree_le f.free f.cap v)
  omega

theorem single (p : Data G z top) (x : V) (n : Nat) :
    Exterior41.total (fun y => keep (Reduction.Bare G x y)
      (if 6 ≤ Reduction.bareDegree G y ∧ degree G y ≠ Reduction.bareDegree G y
        then (n : Int) else 0)) ≤ n := by
  have c : count (Initial34.mixed G) = 1 := p.s.count
  have rhs : Exterior41.total (fun y => keep (Initial34.mixed G y) n) = n := by
    rw [total_keep,c];simp
  apply Int.le_trans _ (Int.le_of_eq rhs)
  apply Exterior41.total_le
  intro y
  simp only [Five36.mixed_iff]
  unfold keep
  split <;> split <;> omega

theorem covers (f : Facts G) (stop : NoSigning G) (done : Complete G) (p : Data G z top)
    {rows : List Row} (ok : rows.map Row.tag = tags) (x : V) : ∃ s ∈ rows, At G x s := by
  have topDegree := degree_le f.free f.cap x
  have split := degree_split G x
  have t := highBare_le G x
  have part := p.s.part
  have line : (Reduction.bareDegree G x,highBare G x,degree G x) ∈ tags := by
    refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (show Reduction.bareDegree G x < 14 by omega),
      List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (show highBare G x < Reduction.bareDegree G x+1 by omega),?_⟩⟩
    by_cases low : Reduction.bareDegree G x ≤ 5
    · have a : active G x := Classical.byContradiction fun n =>
        Nat.not_le_of_gt ((part x).mp n) low
      have min := minJ f.free x a
      have le := degree_mono (show Sub (J G) (marked G) from fun _ _ e => e.1) x
      rw [if_pos low]
      exact List.mem_map.mpr ⟨degree G x-Reduction.bareDegree G x-8,
        List.mem_range.mpr (by omega),by simp;omega⟩
    by_cases eq : degree G x = Reduction.bareDegree G x
    · have ok : ¬ (10 ≤ Reduction.bareDegree G x ∧ 17 + highBare G x < 2 * Reduction.bareDegree G x) := by
        intro bad
        have := family_size f.free f.cap stop done part x eq bad.1
        have := Initial34.br part x
        have := Initial34.ht G x
        omega
      by_cases a : Reduction.bareDegree G x ≤ 8 <;> simp [low,eq,a,ok]
    have := p.s.mark x ((Five36.mixed_iff G x).mp ⟨by omega,eq⟩)
    rw [if_neg low,if_pos (show Reduction.bareDegree G x ≤ 8 by omega)]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨degree G x-Reduction.bareDegree G x-5,
      List.mem_range.mpr (by omega),by simp;omega⟩)
  rw [← ok] at line
  obtain ⟨s,mem,h⟩ := List.mem_map.mp line
  simp only [Row.tag,Prod.mk.injEq] at h
  exact ⟨s,mem,h.1,h.2.1,h.2.2⟩

theorem term_total (p : Data G z top) (P : Prices) (s : V → Row) (a : ∀ x, At G x (s x)) :
    28*P.a + 38*P.h + P.mx + (P.m : Int) * (224+z) + P.w * Selection.width G ≤
    Exterior41.total (fun x => term P (s x)) := by
  have h (x : V) : term P (s x) = keep (active G x) P.a + keep (high G x) P.h +
      keep (Initial34.mixed G x) (P.mx - P.h) +
      (P.m : Int) * keep (active G x) (degree (marked G) x : Int) +
      P.w * ((degree G x:Int) + Reduction.bareDegree G x) := by
    have m : (degree G x:Int) - Reduction.bareDegree G x = degree (marked G) x := by
      have := degree_split G x
      omega
    unfold term
    rw [(a x).bare,(a x).deg,m]
    by_cases b : high G x
    · have off := (p.s.part x).mpr b
      change 6 ≤ Reduction.bareDegree G x at b
      by_cases k : degree G x = Reduction.bareDegree G x
      · have n : ¬ Initial34.mixed G x := fun q => ((Five36.mixed_iff G x).mpr q).2 k
        simp [high,keep,b,off,n,k]
      have t := (Five36.mixed_iff G x).mp ⟨b,k⟩
      simp [high,keep,b,off,t,k]
    have on := Classical.byContradiction fun n => b ((p.s.part x).mp n)
    have n : ¬ Initial34.mixed G x := fun q => b q.1
    change ¬ 6 ≤ Reduction.bareDegree G x at b
    simp [high,keep,b,on,n]
  have sz := p.size
  unfold supportSize at sz
  have hi : count (high G) = 39 := p.hi
  have mx : count (Initial34.mixed G) = 1 := p.s.count
  rw [total_congr h,total_add,total_add,total_add,total_add,total_keep,total_keep,total_keep,
    total_mul,total_mul,sz,hi,mx]
  have hmarks := Int.mul_le_mul_of_nonneg_left p.marks (Int.natCast_nonneg P.m)
  change _ ≤ (28:Int)*P.a + 39*P.h + 1*(P.mx - P.h) + (P.m : Int) *
    Exterior41.total (fun x => keep (active G x) (degree (marked G) x : Int)) +
    P.w * Selection.width G
  omega

end Erdos151.Order67.Master.H39Mixed
