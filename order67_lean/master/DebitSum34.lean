import order67_lean.master.Spend34
import order67_lean.master.DebitCheck34

/-! Add a nonnegative multiple of active debt to the total price. -/
namespace Erdos151.Order67.Master.Spend34
open Reduction Exterior41 LowerPrices Lower33 PurePrices
open scoped Classical
open private covers vertex term_total from order67_lean.master.Spend34
variable {G : Host}

theorem exclude23 (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 34) (p : Exterior G) (pr : PureRows G) (dh : 23 ≤ debt G)
    (root : RootBound G false)
    {lo hi : Int} (lb : lo ≤ Selection.width G) (ub : Selection.width G ≤ hi)
    (ok : Accepts23 lo hi) : False := by
  obtain ⟨P,rate,hp⟩ := ok
  simp only [valid23,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at hp
  obtain ⟨⟨⟨⟨zero,positive⟩,dom⟩,one⟩,pairs⟩ := hp
  have part : Initial34.Partition G := by
    intro v
    constructor
    · intro off
      change 6 ≤ Reduction.bareDegree G v
      rw [← p.pure v off]
      exact degree_ge f.free f.cap done _
    exact fun hv a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hv
  have existsRow := covers f stop p part dom
  let s := fun x => Classical.choose (existsRow x)
  have mem (x) : s x ∈ P.rows := (Classical.choose_spec (existsRow x)).1
  have a (x) : At G x (s x) := (Classical.choose_spec (existsRow x)).2

  have point (x : V) :
      term P (s x) + (rate : Int) * keep (active G x) (5 - (Reduction.bareDegree G x : Int)) ≤
        Exterior41.total (fun y => keep (Reduction.Bare G x y) (charge (s x) (s y))) := by
    have bill := vertex f done part h p pr root ub s a x (one _ (mem x))
    refine Int.le_trans (Int.le_of_eq ?_) bill
    unfold term shift23
    rw [(a x).bare]
    by_cases y : high G x
    · have off := (part x).mpr y
      change 6 ≤ Reduction.bareDegree G x at y
      simp [y,keep,off]
    have on := Classical.byContradiction fun n => y ((part x).mp n)
    change ¬ 6 ≤ Reduction.bareDegree G x at y
    simp only [y,keep,on,if_true,if_false]
    omega
  have total := Exterior41.total_le point
  rw [total_add,total_mul,← debt_eq,term_total f h p part P s a,zero,Int.zero_mul] at total
  have bad := antisymm_total (G := G) (fun x y => charge (s x) (s y))
    (fun x y => pairs _ (mem x) _ (mem y))
  have := Int.mul_le_mul_of_nonneg_left lb (Int.natCast_nonneg P.w)
  have := Int.mul_le_mul_of_nonneg_left dh (Int.natCast_nonneg rate)
  rw [Int.mul_comm _ 23] at this
  omega

end Erdos151.Order67.Master.Spend34
