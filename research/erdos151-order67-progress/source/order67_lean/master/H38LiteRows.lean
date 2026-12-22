import order67_lean.master.H38LiteGeometry

/-! The price domain includes every actual low and every pure high
allowed by the large-neighbour constraints. -/
namespace Erdos151.Order67.Master.H38Lite
open Reduction Exterior41 LowerPrices Lower33
open Five36 (Prices Row At)
open scoped Classical
variable {G : Host} {z : Int} {top : Nat}

theorem covers (f : Facts G) (stop : NoSigning G) (done : Complete G) (p : Data G z top)
    {rows : List Cell} (ok : rows.map (fun t => (t.base.tag,t.away)) = tags) (x : V) :
    ∃ s ∈ rows, At G x s.base ∧ (s.away = true ↔ Selection.inactive G x) := by
  have k := f.free
  have cap := f.cap
  obtain ⟨r,L,ret,_⟩ := completedLinks k
  have hi := degree_le k cap x
  have h := degree_split G x
  have t := highBare_le G x
  have line : ((Reduction.bareDegree G x,highBare G x,degree G x),decide (Selection.inactive G x)) ∈ tags := by
    refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (show Reduction.bareDegree G x < 14 by omega),
      List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (show highBare G x < Reduction.bareDegree G x+1 by omega),?_⟩⟩
    by_cases small : Reduction.bareDegree G x ≤ 5
    · have min := degree_ge k cap done x
      have := p.positive x (show ¬ 6 ≤ Reduction.bareDegree G x by omega)
      rw [if_pos small]
      by_cases off : Selection.inactive G x
      · rw [decide_eq_true off]
        apply List.mem_append_right
        exact List.mem_map.mpr ⟨degree G x-max 6 (Reduction.bareDegree G x+5),
          List.mem_range.mpr (by omega),by simp;omega⟩
      have on : active G x := Classical.byContradiction fun no => off ⟨no,by unfold high;omega⟩
      have := cross_le f.free on
      rw [decide_eq_false off]
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨degree G x-(Reduction.bareDegree G x+8),List.mem_range.mpr (by omega),
        by simp;omega⟩
    have flag : ¬ Selection.inactive G x := fun h => h.2 (by unfold high;omega)
    have pv := p.pure x (show 6 ≤ Reduction.bareDegree G x by omega)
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
    simp [small,valid,pv,flag]
  rw [← ok] at line
  obtain ⟨s,mem,hs⟩ := List.mem_map.mp line
  simp only [Row.tag,Prod.mk.injEq] at hs
  exact ⟨s,mem,⟨hs.1.1,hs.1.2.1,hs.1.2.2⟩,by rw [hs.2];simp⟩

theorem term_total (f : Facts G) (p : Data G z top) (P : Prices) (s : V → Row) (q : V → Bool)
    (flag : ∀ x, q x = true ↔ Selection.inactive G x)
    (a : ∀ x, At G x (s x)) :
    28*P.a + 38*P.h + P.mx + (P.m : Int) * (224+z) + P.w * Selection.width G ≤
    Exterior41.total (fun x => term P (s x) (q x)) := by
  have h (x : V) : keep (active G x) P.a + keep (high G x) P.h +
      keep (Selection.inactive G x) (P.mx - (P.m:Int)*(crossing G-5)) +
      (P.m : Int) * keep (active G x) (degree (marked G) x : Int) +
      P.w * ((degree G x:Int) + Reduction.bareDegree G x) ≤ term P (s x) (q x) := by
    have m : (degree G x:Int) - Reduction.bareDegree G x = degree (marked G) x := by
      have := degree_split G x
      omega
    unfold term
    rw [(a x).bare,(a x).deg,m]
    by_cases b : high G x
    · have off : ¬ active G x := fun t => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap t) b
      change 6 ≤ Reduction.bareDegree G x at b
      have deg := p.pure x b
      simp [keep,Selection.inactive,high,b,off]
    change ¬ 6 ≤ Reduction.bareDegree G x at b
    by_cases act : active G x
    · simp [keep,flag,Selection.inactive,high,b,act]
    have ci := p.inactive x ⟨act,b⟩
    simp [keep,flag,Selection.inactive,high,b,act,←ci,Int.mul_sub]
    omega
  have sz := p.size
  have hi := p.hi
  have mx : count (Selection.inactive G) = 1 := by
    have := Across.inactive_count f.free f.cap
    omega
  unfold supportSize at sz
  change count (high G) = 38 at hi
  apply Int.le_trans _ (Exterior41.total_le h)
  rw [total_add,total_add,total_add,total_add,total_keep,total_keep,total_keep,
    total_mul,total_mul,sz,hi,mx]
  have hmarks := Int.mul_le_mul_of_nonneg_left p.marks (Int.natCast_nonneg P.m)
  rw [Int.mul_add] at hmarks
  change _ ≤ (28:Int)*P.a + 38*P.h + 1*(P.mx - (P.m:Int)*(crossing G-5)) + (P.m : Int) *
    Exterior41.total (fun x => keep (active G x) (degree (marked G) x : Int)) +
    P.w * Selection.width G
  omega

end Erdos151.Order67.Master.H38Lite
