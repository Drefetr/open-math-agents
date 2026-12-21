import order67_lean.master.Cut31Bound

/-! Sum the signed bare-edge payments against the actual mixed vertex.
The same prices apply throughout each indicated interval of widths. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
variable {M : Int} {G : Host}

namespace Cut31

theorem term_total (p : Data M G) (P : Prices) (s : V → Row) (a : ∀ x, At G x (s x)) :
    31*P.a + 35*P.h + P.mx + (P.m : Int) * M + P.w * Selection.width G ≤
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
      · have n : ¬ Initial34.mixed G x := fun q => ((mixed_iff G x).mpr q).2 k
        simp [high,keep,b,off,n,k]
      have t := (mixed_iff G x).mp ⟨b,k⟩
      simp [high,keep,b,off,t,k]
    have on := Classical.byContradiction fun n => b ((p.s.part x).mp n)
    have n : ¬ Initial34.mixed G x := fun q => b q.1
    change ¬ 6 ≤ Reduction.bareDegree G x at b
    simp [high,keep,b,on,n]
  have sz := p.size
  unfold supportSize at sz
  have hi : count (high G) = 36 := p.hi
  have mx : count (Initial34.mixed G) = 1 := p.s.count
  rw [total_congr h,total_add,total_add,total_add,total_add,total_keep,total_keep,total_keep,
    total_mul,total_mul,sz,hi,mx]
  have hmarks := Int.mul_le_mul_of_nonneg_left p.marks (Int.natCast_nonneg P.m)
  change _ ≤ (31:Int)*P.a + 36*P.h + 1*(P.mx - P.h) + (P.m : Int) *
    Exterior41.total (fun x => keep (active G x) (degree (marked G) x : Int)) +
    P.w * Selection.width G
  omega

end Cut31
end Erdos151.Order67.Master
