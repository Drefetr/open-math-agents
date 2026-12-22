import order67_lean.master.DebtSlopeBill
import order67_lean.master.SlopeCheck34

/-! The incidence and private prices, the two residual comparisons and the
active debt all use a single assignment of the actual vertex rows. -/
namespace Erdos151.Order67.Master.Spend34
open private vertex from order67_lean.master.Spend34
private abbrev debt_vertex := @vertex
namespace Sloped
open Reduction Exterior41 LowerPrices Lower33 PurePrices
open scoped Classical
open private keep_ADD from order67_lean.master.PurePrices
open private covers term_total from order67_lean.master.Spend34
open private all_rates from order67_lean.master.SlopeCheck34
variable {G : Host} {e w d : Int}

theorem excludeAtDebt (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 34) (p : Exterior G) (pr : PureRows G)
    (root : RootBound G false) (slope : Bound G)
    (eq : exc (J G) = e) (eqw : Selection.width G = w) (lo : d ≤ debt G)
    (ok : AtDebt e w d) : False := by
  obtain ⟨P,cells,q,hp⟩ := ok
  have ub := Int.le_of_eq eqw
  simp only [debtValid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at hp
  obtain ⟨⟨⟨positive,dom⟩,one⟩,pairs⟩ := hp
  have part : Initial34.Partition G := by
    intro x
    constructor
    · intro off
      change 6 ≤ Reduction.bareDegree G x
      rw [← p.pure x off]
      exact degree_ge f.free f.cap done _
    exact fun hv a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hv
  have existsCell (x : V) : ∃ s ∈ cells, At G x s.base := by
    have list : (cells.map Cell.base).map Row.tag = tags := by rw [List.map_map]; exact dom
    obtain ⟨r,mem,atRow⟩ := covers (P := {P with rows := cells.map Cell.base}) f stop p part list x
    obtain ⟨s,inS,rfl⟩ := List.mem_map.mp mem
    exact ⟨s,inS,atRow⟩
  let s := fun x => Classical.choose (existsCell x)
  let r := fun x => (s x).base
  have mem (x) : s x ∈ cells := (Classical.choose_spec (existsCell x)).1
  have a (x) : At G x (r x) := (Classical.choose_spec (existsCell x)).2
  have priced (x : V) : term P (r x) +
      (q:Int)*keep (active G x) (5 - (Reduction.bareDegree G x:Int)) ≤ Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (cost (s x) (s y))) := by
    have good := one _ (mem x)
    simp only [checkOne,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at good
    let m := ((s x).rates.map (Sloped.vertex e w (r x))).sum
    have base := @debt_vertex G false (shift (shiftDebt P q (r x)) m) w f done part h p pr root ub r a x good.2
    have extra := all_rates part slope eq ub r a x (s x).rates good.1
    have adj : term (shift (shiftDebt P q (r x)) m) (r x) = term P (r x) +
        (q:Int)*keep (active G x) (5 - (Reduction.bareDegree G x:Int)) + m := by
      simp only [term,shift,shiftDebt,(a x).bare]
      by_cases y : high G x
      · have off := (part x).mpr y
        change 6 ≤ Reduction.bareDegree G x at y
        simp only [y,keep,off,if_true,if_false]
        omega
      have on := Classical.byContradiction fun n => y ((part x).mp n)
      change ¬ 6 ≤ Reduction.bareDegree G x at y
      simp only [y,keep,on,if_true,if_false]
      omega
    rw [adj] at base
    simp only [cost,keep_ADD,total_add]
    unfold m r at *
    omega
  have total := Exterior41.total_le priced
  rw [total_add,total_mul,← debt_eq,term_total f h p part P r a,eq,eqw] at total
  have bad := antisymm_total (G := G) (fun x y => cost (s x) (s y))
    (fun x y => pairs _ (mem x) _ (mem y))
  have := Int.mul_le_mul_of_nonneg_left lo (Int.natCast_nonneg q)
  omega

end Sloped
end Erdos151.Order67.Master.Spend34
