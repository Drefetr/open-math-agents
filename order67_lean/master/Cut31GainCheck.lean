import order67_lean.master.Cut31GainSlope
import order67_lean.master.Cut31Sum
import order67_lean.master.Cut31GainBill

namespace Erdos151.Order67.Master.Cut31
namespace Gain
open Reduction Exterior41 LowerPrices Lower33
open PurePrices (antisymm_total)
open scoped Classical
open private keep_ADD keep_MUL keep_NEG sum_neg from order67_lean.master.PurePrices
variable {M : Int} {G : Host} {w : Int}

private theorem keep_sub (P : Prop) (a b : Int) : keep P (a-b) = keep P a - keep P b := by
  by_cases h : P <;> simp [keep,h]

private theorem one_rate (part : Initial34.Partition G) (l : Lower) (f : Facts G) (p : Data M G) (stop : NoSigning G) (five : crossing G = 5)
    (ub : Selection.width G ≤ w)
    (s : V → Row) (atRow : ∀ x, At G x (s x)) (x : V) (i : Rate) (ok : allowed (s x) i) :
    0 ≤ Gain.vertex M w (s x) i + Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (edge (s y) i)) := by
  obtain ⟨hi,pure,lo,uv,rate,nv,left,right⟩ := ok
  have hx : high G x := by change 6 ≤ Reduction.bareDegree G x; rw [← (atRow x).bare];exact hi
  have hits (y : V) : (s y).b-(s y).t = Selection.r G y := by
    rw [(atRow y).bare,(atRow y).high,Initial34.ht]
    have := Initial34.br part y
    omega
  have hit : 0 < Selection.r G x := by rw [← hits]; omega
  rw [(atRow x).deg] at left right
  rw [(atRow x).deg,(atRow x).bare] at pure
  have charge := gain_slope l f p stop five x hx pure hit _ _ _ _ uv nv rate left right
  have width := Int.mul_le_mul_of_nonneg_left ub nv
  have mass : Exterior41.total (fun y => keep (Reduction.Bare G x y) (edge (s y) i)) =
      (i.price:Int) * (-(2*i.v*neighbours (Selection.bareNet G)
        (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) -
      (i.u-i.v)*neighbours (Selection.bareNet G)
        (fun y => 2*(Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then (degree G y:Int)-Reduction.bareDegree G y else 2*(degree G y:Int))) x) := by
    have ds (y : V) := (atRow y).deg
    have bs (y : V) := (atRow y).bare
    simp only [edge,hits,ds,keep_sub,keep_MUL,keep_NEG,total_sub,total_mul,sum_neg,
      neighbours,Selection.bareNet]
    simp only [bs]
  rw [mass]
  simp only [Gain.vertex,hits,(atRow x).deg,← Int.mul_add]
  apply Int.mul_nonneg (Int.natCast_nonneg _)
  rw [Int.mul_sub i.v,Int.mul_sub (i.u-i.v),← Int.mul_assoc i.v 2,
    Int.mul_comm i.v 2] at charge
  omega

private theorem all_rates (part : Initial34.Partition G) (l : Lower) (f : Facts G) (p : Data M G) (stop : NoSigning G) (five : crossing G = 5)
    (ub : Selection.width G ≤ w)
    (s : V → Row) (atRow : ∀ x, At G x (s x)) (x : V) (rates : List Rate)
    (ok : ∀ i ∈ rates, allowed (s x) i) :
    0 ≤ (rates.map (Gain.vertex M w (s x))).sum + Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (rates.map (edge (s y))).sum) := by
  induction rates with
  | nil => simp [keep,total_zero]
  | cons i is ih =>
    have more := ih (fun j h => ok _ (List.mem_cons_of_mem _ h))
    have first := one_rate part l f p stop five ub s atRow x i (ok _ (by simp))
    simp only [List.map_cons,List.sum_cons,keep_ADD,total_add]
    omega

theorem exclude (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (p : Data M G) (pr : PureRows G) (tables : ShortTables) (five : crossing G = 5)
    {lo : Int} (lb : lo ≤ Selection.width G) (ub : Selection.width G ≤ w)
    (ok : Accepts M lo w) : False := by
  obtain ⟨P,cells,hp⟩ := ok
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at hp
  obtain ⟨⟨⟨positive,dom⟩,one⟩,pairs⟩ := hp
  have part := p.s.part
  have existsCell (x : V) : ∃ s ∈ cells, At G x s.base := by
    have list : (cells.map Cell.base).map Row.tag = tags := by rw [List.map_map]; exact dom
    obtain ⟨r,mem,atRow⟩ := covers (P := {P with rows := cells.map Cell.base}) f stop done p list x
    obtain ⟨s,inS,rfl⟩ := List.mem_map.mp mem
    exact ⟨s,inS,atRow⟩
  let s := fun x => Classical.choose (existsCell x)
  let r := fun x => (s x).base
  have mem (x) : s x ∈ cells := (Classical.choose_spec (existsCell x)).1
  have a (x) : At G x (r x) := (Classical.choose_spec (existsCell x)).2
  have priced (x : V) : term P (r x) ≤ Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (cost (s x) (s y))) := by
    have good := one _ (mem x)
    simp only [checkOne,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at good
    let m := ((s x).rates.map (Gain.vertex M w (r x))).sum
    have base := @Cut31.vertex M G (shift P m) w f done part p pr l tables ub r a x good.2
    have extra := all_rates part l f p stop five ub r a x (s x).rates good.1
    have adj : term (shift P m) (r x) = term P (r x) + m := by
      simp only [term,shift]
      split <;> [split <;> omega;omega]
    rw [adj] at base
    simp only [cost,keep_ADD,total_add]
    unfold m r at *
    omega
  have total := Exterior41.total_le priced
  have := term_total p P r a
  have bad := antisymm_total (G := G) (fun x y => cost (s x) (s y))
    (fun x y => pairs _ (mem x) _ (mem y))
  have := Int.mul_le_mul_of_nonneg_left lb (Int.natCast_nonneg P.w)
  omega

end Gain
end Erdos151.Order67.Master.Cut31
