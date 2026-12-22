import order67_lean.master.SmallSlope35
import order67_lean.master.Family33
import order67_lean.master.Cut31Bill
import order67_lean.master.MixedSh
import order67_lean.master.PurePricesSum

/-! Exactly one mixed high and no inactive low. Each vertex has at most
one incident bare edge ending at the mixed high. -/
namespace Erdos151.Order67.Master.Cut31
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
variable {M : Int} {G : Host} {x : V} {P : Prices} {u : Int}

structure Split (G : Host) : Prop where
  part : Initial34.Partition G
  count : Reduction.count (Initial34.mixed G) = 1
  mark : ∀ v, Initial34.mixed G v → 5 ≤ degree (marked G) v

structure Data (M : Int) (G : Host) : Prop where
  s : Split G
  hi : Reduction.highCount G = 36
  size : supportSize G = 31
  marks : M ≤ Exterior41.total (fun x => keep (active G x) (degree (marked G) x : Int))
  span : ∀ Q, Witness G Q → order Q = supportSize G

open private spans from order67_lean.master.SmallSlope35

theorem geometry (tables : ShortTables) (f : Facts G) (stop : NoSigning G) (hi : Reduction.highCount G = 36)
    (size : supportSize G = 31) (e : exc (J G) ≤ 26) (five : M ≤ 248 + exc (J G) + crossing G)
    (_cut : 5 ≤ crossing G) (few : crossing G ≤ 7) (one : count (exposed G) = 1) :
    Data M G ∧ 0 ≤ Selection.width G ∧ Selection.width G ≤ 1464 ∧ Selection.width G % 2 = 0 := by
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
  refine ⟨⟨s,hi,size,?_,fun _ w => spans f tables size e w⟩,?_,?_⟩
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

theorem mixed_iff (G : Host) (v : V) :
    6 ≤ Reduction.bareDegree G v ∧ degree G v ≠ Reduction.bareDegree G v ↔ Initial34.mixed G v := by
  unfold Initial34.mixed high
  have link : support (marked G) v ↔ 0 < degree (marked G) v := WitnessCore.support_iff_degree_pos
  rw [link]
  have := degree_split G v
  omega

theorem single (p : Data M G) (x : V) (n : Nat) :
    Exterior41.total (fun y => keep (Reduction.Bare G x y)
      (if 6 ≤ Reduction.bareDegree G y ∧ degree G y ≠ Reduction.bareDegree G y
        then (n : Int) else 0)) ≤ n := by
  have c : count (Initial34.mixed G) = 1 := p.s.count
  have rhs : Exterior41.total (fun y => keep (Initial34.mixed G y) n) = n := by
    rw [total_keep,c];simp
  apply Int.le_trans _ (Int.le_of_eq rhs)
  apply Exterior41.total_le
  intro y
  simp only [mixed_iff]
  unfold keep
  split <;> split <;> omega

structure At (G : Host) (x : V) (s : Row) : Prop where
  bare : s.b = Reduction.bareDegree G x
  high : s.t = highBare G x
  deg : s.d = degree G x

theorem covers (f : Facts G) (stop : NoSigning G) (done : Complete G) (p : Data M G)
    (ok : P.rows.map Row.tag = tags) (x : V) : ∃ s ∈ P.rows, At G x s := by
  have top := degree_le f.free f.cap x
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
    have := p.s.mark x ((mixed_iff G x).mp ⟨by omega,eq⟩)
    rw [if_neg low,if_pos (show Reduction.bareDegree G x ≤ 8 by omega)]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨degree G x-Reduction.bareDegree G x-5,
      List.mem_range.mpr (by omega),by simp;omega⟩)
  rw [← ok] at line
  obtain ⟨s,mem,h⟩ := List.mem_map.mp line
  simp only [Row.tag,Prod.mk.injEq] at h
  exact ⟨s,mem,h.1,h.2.1,h.2.2⟩

theorem At.index {s : Row} (a : At G x s) (part : Initial34.Partition G) :
    s.index = key G x := by
  have eq : Reduction.bareDegree G x ≤ 5 ↔ active G x := by
    refine ⟨fun low => Classical.byContradiction fun n => Nat.not_le_of_gt ((part x).mp n) low,?_⟩
    intro a
    exact Nat.le_of_not_gt fun h => (part x).mpr h a
  simp only [Row.index,key,a.bare,a.high,a.deg,eq]

end Erdos151.Order67.Master.Cut31
