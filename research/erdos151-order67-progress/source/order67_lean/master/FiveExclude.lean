import order67_lean.master.FiveBound

/-! Sum the signed bare-edge payments against the actual mixed vertex.
The same prices apply throughout each indicated interval of widths. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
variable {G : Host}

namespace FivePrices

theorem term_total (p : Data G) (P : Prices) (s : V → Row) (a : ∀ x, At G x (s x)) :
    33*P.a + 33*P.h + P.mx + (P.m : Int) * 287 + P.w * Selection.width G ≤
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
  have hi : count (high G) = 34 := p.hi
  have mx : count (Initial34.mixed G) = 1 := p.s.count
  rw [total_congr h,total_add,total_add,total_add,total_add,total_keep,total_keep,total_keep,
    total_mul,total_mul,sz,hi,mx]
  have hmarks := Int.mul_le_mul_of_nonneg_left p.marks (Int.natCast_nonneg P.m)
  change _ ≤ (33:Int)*P.a + 34*P.h + 1*(P.mx - P.h) + (P.m : Int) *
    Exterior41.total (fun x => keep (active G x) (degree (marked G) x : Int)) +
    P.w * Selection.width G
  omega

end FivePrices

open FivePrices

theorem exclude_mixed_active (f : Facts G) (l : Lower) (tables : ShortTables)
    (stop : NoSigning G) (done : Complete G) (h : Reduction.highCount G = 34)
    (sz : supportSize G = 33) (e : exc (J G) ≤ 24) (five : 5 ≤ crossing G)
    (few : crossing G ≤ 7) (oneMixed : count (exposed G) = 1)
    (tests : ∀ w : Int, 0 ≤ w → w ≤ 1452 → w%2 = 0 →
      ∃ a b, a ≤ w ∧ w ≤ b ∧ FivePrices.Accepts a b) : False := by
  obtain ⟨p,lo,hi,md⟩ := geometry f stop h sz e five few oneMixed
  obtain ⟨a,b,lb,ub,P,hp⟩ := tests _ lo hi md
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have pr := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  simp only [FivePrices.valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at hp
  obtain ⟨⟨⟨positive,dom⟩,one⟩,pairs⟩ := hp
  have existsRow := FivePrices.covers f stop done p dom
  let s := fun x => Classical.choose (existsRow x)
  have mem (x) : s x ∈ P.rows := (Classical.choose_spec (existsRow x)).1
  have atx (x) : FivePrices.At G x (s x) := (Classical.choose_spec (existsRow x)).2
  have total := Exterior41.total_le
    (fun x => FivePrices.vertex f done p.s.part p pr.pure l tables ub s atx x (one _ (mem x)))
  have lower := term_total p P s atx
  have bad := PurePrices.antisymm_total (G := G) (fun x y => FivePrices.charge (s x) (s y))
    (fun x y => pairs _ (mem x) _ (mem y))
  have := Int.mul_le_mul_of_nonneg_left lb (Int.natCast_nonneg P.w)
  omega

end Erdos151.Order67.Master
