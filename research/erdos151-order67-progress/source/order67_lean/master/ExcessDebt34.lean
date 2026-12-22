import order67_lean.master.Spend34
import order67_lean.master.CapPrice34
import order67_lean.master.SlopeChecks34

/-! Charge both active debt and pure excess on the same incidence graph. -/
namespace Erdos151.Order67.Master.Spend34
open Reduction Exterior41 LowerPrices Lower33 PurePrices
open scoped Classical
open private covers vertex term_total from order67_lean.master.Spend34
variable {G : Host}

theorem excess_debt (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 34) (p : Exterior G) (pr : PureRows G)
    (root : RootBound G false) (ub : Selection.width G ≤ 1382) :
    26 * (pureX G : Int) + 17 * debt G ≤ 2856 := by
  obtain ⟨rows,hp⟩ := cap_price
  let P : Prices := ⟨-170009000,-3009000,0,0,rows⟩
  simp only [capCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at hp
  obtain ⟨⟨dom,one⟩,pairs⟩ := hp
  have part : Initial34.Partition G := by
    intro v
    constructor
    · intro off
      change 6 ≤ Reduction.bareDegree G v
      rw [← p.pure v off]
      exact degree_ge f.free f.cap done _
    exact fun hv a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hv
  have existsRow := covers (P := P) f stop p part dom
  let s := fun x => Classical.choose (existsRow x)
  have mem (x) : s x ∈ P.rows := (Classical.choose_spec (existsRow x)).1
  have a (x) : At G x (s x) := (Classical.choose_spec (existsRow x)).2

  let excess := fun v => if support (marked G) v then 0 else Reduction.bareDegree G v - 9
  have sum : Exterior41.total (fun v => (excess v : Int)) = (pureX G : Int) := by
    change _ = (Reduction.total excess : Int)
    unfold Reduction.total Exterior41.total
    induction List.finRange 67 with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have point (x : V) :
      term P (s x) + 34000000 * keep (active G x) (5 - (Reduction.bareDegree G x : Int)) +
        52000000 * (excess x : Int) ≤
        Exterior41.total (fun y => keep (Reduction.Bare G x y) (charge (s x) (s y))) := by
    have bill := vertex f done part h p pr root ub s a x (one _ (mem x))
    refine Int.le_trans (Int.le_of_eq ?_) bill
    unfold term capShift
    rw [(a x).bare]
    by_cases y : high G x
    · have off := (part x).mpr y
      have z := p.pure x off
      have none : ¬ support (marked G) x := by
        intro e
        have := WitnessCore.support_iff_degree_pos.mp e
        have := degree_split G x
        omega
      change 6 ≤ Reduction.bareDegree G x at y
      simp [y,keep,off,P,excess,none]
    have on := Classical.byContradiction fun n => y ((part x).mp n)
    change ¬ 6 ≤ Reduction.bareDegree G x at y
    have z : excess x = 0 := by unfold excess; split <;> omega
    simp [P,y,keep,on,z]
  have total := Exterior41.total_le point
  rw [total_add,total_add,total_mul,total_mul,← debt_eq,sum,term_total f h p part P s a] at total
  have bad := antisymm_total (G := G) (fun x y => charge (s x) (s y))
    (fun x y => pairs _ (mem x) _ (mem y))
  have e := Int.le_trans total bad
  simp only [P,Int.zero_mul,Int.natCast_zero,Int.add_zero] at e
  omega

end Erdos151.Order67.Master.Spend34
