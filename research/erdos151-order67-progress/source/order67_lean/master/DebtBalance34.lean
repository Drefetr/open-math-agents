import order67_lean.master.Spend34
import order67_lean.master.DebtBill34

/-! Add a nonnegative multiple of active debt to the total price. -/
namespace Erdos151.Order67.Master.Spend34
open Reduction Exterior41 LowerPrices Lower33 PurePrices
open scoped Classical
open private covers vertex term_total from order67_lean.master.Spend34
variable {G : Host}

theorem debt_balance (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 34) (p : Exterior G) (pr : PureRows G)
    (root : RootBound G false)
    {u : Int} {q : Nat} {a₀ h₀ m : Int} {w : Nat} (ub : Selection.width G ≤ u)
    (ok : DebtPrice u q a₀ h₀ m w) :
    33*a₀ + 34*h₀ + m * (264 + exc (J G)) + (w:Int)*Selection.width G + (q:Int)*debt G ≤ 0 := by
  obtain ⟨rows,hp⟩ := ok
  let P : Prices := ⟨a₀,h₀,m,w,rows⟩
  change checkDebt P q u = true at hp
  simp only [checkDebt,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at hp
  obtain ⟨⟨dom,one⟩,pairs⟩ := hp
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
      term P (s x) + (q : Int) * keep (active G x) (5 - (Reduction.bareDegree G x : Int)) ≤
        Exterior41.total (fun y => keep (Reduction.Bare G x y) (charge (s x) (s y))) := by
    have bill := vertex f done part h p pr root ub s a x (one _ (mem x))
    refine Int.le_trans (Int.le_of_eq ?_) bill
    unfold term shiftDebt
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
  rw [total_add,total_mul,← debt_eq,term_total f h p part P s a] at total
  have bad := antisymm_total (G := G) (fun x y => charge (s x) (s y))
    (fun x y => pairs _ (mem x) _ (mem y))
  exact Int.le_trans total bad

end Erdos151.Order67.Master.Spend34
