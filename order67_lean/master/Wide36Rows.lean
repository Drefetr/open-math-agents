import order67_lean.master.Wide36Geometry

/-! The price domain includes every actual low and every pure high
allowed by the large-neighbour constraints. -/
namespace Erdos151.Order67.Master.Wide36
open Reduction Exterior41 LowerPrices Lower33
open Five36 (Prices Row At)
open scoped Classical
variable {G : Host} {ia m : Nat}

theorem covers (f : Facts G) (stop : NoSigning G) (done : Complete G) (_p : Data G ia m)
    {rows : List Row} (ok : rows.map Row.tag = tags) (x : V) :
    ∃ s ∈ rows, At G x s := by
  have k := f.free
  have cap := f.cap
  obtain ⟨r,L,ret,_⟩ := completedLinks k
  have hi := degree_le k cap x
  have h := degree_split G x
  have t := highBare_le G x
  have line : (Reduction.bareDegree G x,highBare G x,degree G x) ∈ tags := by
    refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (show Reduction.bareDegree G x < 14 by omega),
      List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (show highBare G x < Reduction.bareDegree G x+1 by omega),?_⟩⟩
    by_cases small : Reduction.bareDegree G x ≤ 5
    · have min := degree_ge k cap done x
      have := mark k stop x (positive k cap done x (show ¬ 6 ≤ Reduction.bareDegree G x by omega))
      rw [if_pos small]
      exact List.mem_map.mpr ⟨degree G x-max 6 (Reduction.bareDegree G x+5),
        List.mem_range.mpr (by omega),by simp;omega⟩
    by_cases pv : degree G x = Reduction.bareDegree G x
    swap
    · have := mark k stop x pv
      rw [if_neg small,if_pos (show Reduction.bareDegree G x ≤ 8 by omega)]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨degree G x-Reduction.bareDegree G x-5,
        List.mem_range.mpr (by omega),by simp;omega⟩)
    have valid : ¬ (11 ≤ Reduction.bareDegree G x ∧ 17+highBare G x < 2*Reduction.bareDegree G x) := by
      intro bad
      have bound := Anchors.eleven k cap (ret x) (by omega)
      rcases (show Reduction.bareDegree G x = 11 ∨ Reduction.bareDegree G x = 12 ∨
          Reduction.bareDegree G x = 13 by omega) with b11|b12|b13
      · omega
      · have q : highBare G x ≠ 6 := noPure k cap x (pv.trans b12) b12
        omega
      · have := fourLow k cap stop x pv b13
        omega
    by_cases a : Reduction.bareDegree G x ≤ 8 <;> simp [small,pv,a,valid]
  rw [← ok] at line
  obtain ⟨s,mem,hs⟩ := List.mem_map.mp line
  simp only [Row.tag,Prod.mk.injEq] at hs
  exact ⟨s,mem,hs.1,hs.2.1,hs.2.2⟩


theorem single (p : Data G ia m) (x : V) (n : Nat) :
    Exterior41.total (fun y => keep (Reduction.Bare G x y)
      (if 6 ≤ Reduction.bareDegree G y ∧ degree G y ≠ Reduction.bareDegree G y
        then (n : Int) else 0)) ≤ (n : Int)*m := by
  have rhs : Exterior41.total (fun y => keep (mixed G y) n) = (n : Int)*m := by
    rw [total_keep,p.countM,Int.mul_comm]
  apply Int.le_trans _ (Int.le_of_eq rhs)
  apply Exterior41.total_le
  intro y
  unfold keep mixed high core
  split <;> split <;> omega

theorem term_total (f : Facts G) (p : Data G ia m) (P : Prices) (δ : Int) (s : V → Row)
    (a : ∀ x, At G x (s x)) :
    31*P.a + (ia:Int)*δ + (36-(m:Int))*P.h + (m:Int)*P.mx +
      (P.m:Int) * (8*(31-(ia:Int))+30) + (P.w:Int)*Selection.width G ≤
    Exterior41.total (fun x => term P δ (s x)) := by
  have h (x : V) : term P δ (s x) =
      keep (Small35.lows G x) P.a + keep (Selection.inactive G x) δ + keep (high G x) P.h +
      keep (mixed G x) (P.mx-P.h) + (P.m:Int) * keep (active G x) (degree (marked G) x : Int) +
      P.w * ((degree G x:Int) + Reduction.bareDegree G x) := by
    have mass : (degree G x:Int) - Reduction.bareDegree G x = degree (marked G) x := by
      have := degree_split G x
      omega
    unfold term
    rw [(a x).bare,(a x).deg,mass]
    by_cases b : high G x
    · have off : ¬ active G x := by
        intro t
        exact Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap t) b
      change 6 ≤ Reduction.bareDegree G x at b
      by_cases eq : degree G x = Reduction.bareDegree G x <;>
        simp [keep,Selection.inactive,Small35.lows,mixed,core,high,b,p.on x,off,eq]
    change ¬ 6 ≤ Reduction.bareDegree G x at b
    by_cases ac : active G x <;>
      simp [keep,Selection.inactive,Small35.lows,mixed,high,b,p.on x,ac]
  have hi : count (high G) = 36 := p.hi
  have lc : count (Small35.lows G) = 31 := by
    have eq : count (high G) + count (Small35.lows G) = count (fun _ : V => True) := by
      refine Nat.le_antisymm (count_disjoint_le (fun _ _ => trivial) (fun _ _ => trivial)
        (fun _ y z => z y)) (count_cover_le (fun i _ => Classical.em (high G i)))
    rw [count_all] at eq
    omega
  rw [total_congr h,total_add,total_add,total_add,total_add,total_add,
    total_keep,total_keep,total_keep,total_keep,total_mul,total_mul,hi,lc,p.inactive,p.countM]
  have paid := Int.mul_le_mul_of_nonneg_left p.markedSum (Int.natCast_nonneg P.m)
  unfold Selection.width
  rw [Int.sub_mul (36:Int),Int.mul_sub (m:Int)]
  omega

end Erdos151.Order67.Master.Wide36
