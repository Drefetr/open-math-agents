import order67_lean.master.Wide38Bound
import order67_lean.master.Wide38Linear
import order67_lean.master.Wide38Busy

/-! Sum the second-deletion prices. The mixed neighbour correction
counts only actual bare neighbours of a pure root. -/
namespace Erdos151.Order67.Master.Wide38
open Five36 (Prices Row At)
open Five36.Sloped (Cell Rate shift)
open Small35 (low)
open Reduction Exterior41 LowerPrices Lower33
open PurePrices (antisymm_total)
open scoped Classical
open Wide37 (term busy bonus debit hits cost pairOk)
open private keep_ADD keep_MUL keep_NEG sum_neg from order67_lean.master.PurePrices
open Wide36 (tags tilt allowed edge core mixed)
open Spend36.Sloped.Busy (CapDoubles)
variable {G : Host} {w z : Int} {m r cap : Nat}

private theorem keep_sub (P : Prop) (a b : Int) : keep P (a-b) = keep P a - keep P b := by
  by_cases h : P <;> simp [keep,h]


private theorem hit_count (G : Host) (x : V) (c : Int) :
    Exterior41.total (fun y => keep (Reduction.Bare G x y)
      (if 6 ≤ Reduction.bareDegree G y ∧ degree G y ≠ Reduction.bareDegree G y then c else 0)) =
      (hits G x:Int)*c := by
  unfold Wide37.hits into
  rw [← total_keep]
  apply total_congr
  intro y
  change keep _ _ = keep (mixed G y ∧ Reduction.Bare G x y) _
  unfold keep mixed high core
  split <;> split <;> simp_all

private theorem one_rate (done : Complete G) (l : Lower) (f : Facts G) (p : Data G m z)
    (ub : Selection.width G ≤ w)
    (s : V → Row) (atRow : ∀ x, At G x (s x)) (x : V)
    (able : degree G x = Reduction.bareDegree G x → r < low G x → Colourable (inherited G (highExterior G x))) (i : Rate) (ok : allowed r (s x) i) :
    0 ≤ vertex m z w (s x) i + Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (edge (s y) i)) := by
  obtain ⟨hi,pure,lo,uv,nv,left,right⟩ := ok
  have hitsEq (y : V) : (s y).b-(s y).t = low G y := by
    rw [(atRow y).bare,(atRow y).high,Initial34.ht]
    rfl
  have hit : r < low G x := by rw [← hitsEq]; omega
  rw [(atRow x).deg] at left right
  rw [(atRow x).deg,(atRow x).bare] at pure
  have charge := slope l f done p x pure (able pure hit) _ _ _ _ uv nv left right
  have width := Int.mul_le_mul_of_nonneg_left ub nv
  have mass : Exterior41.total (fun y => keep (Reduction.Bare G x y) (edge (s y) i)) =
      (i.price:Int) * (-(2*i.v*neighbours (Selection.bareNet G)
        (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) -
      2*(i.u-i.v)*neighbours (Selection.bareNet G)
        (debit G) x + (hits G x:Int) * (2*(i.a-i.b))) := by
    have ds (y : V) := (atRow y).deg
    have bs (y : V) := (atRow y).bare
    simp only [edge,hitsEq,ds,keep_ADD,keep_sub,keep_MUL,keep_NEG,total_sub,total_mul,total_add,sum_neg,
      neighbours,Selection.bareNet]
    simp only [bs,hit_count,debit,keep_ADD,total_add]
  rw [mass]
  simp only [vertex,hitsEq,(atRow x).deg,← Int.mul_add]
  apply Int.mul_nonneg (Int.natCast_nonneg _)
  rw [Int.mul_sub i.v,Int.mul_sub (i.u-i.v),← Int.mul_assoc i.v 2,← Int.mul_assoc (i.u-i.v) 2,
    Int.mul_comm i.v 2,Int.mul_comm (i.u-i.v) 2] at charge
  omega

private theorem all_rates (done : Complete G) (l : Lower) (f : Facts G) (p : Data G m z)
    (ub : Selection.width G ≤ w)
    (s : V → Row) (atRow : ∀ x, At G x (s x)) (x : V)
    (able : degree G x = Reduction.bareDegree G x → r < low G x → Colourable (inherited G (highExterior G x))) (rates : List Rate)
    (ok : ∀ i ∈ rates, allowed r (s x) i) :
    0 ≤ (rates.map (vertex m z w (s x))).sum + Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (rates.map (edge (s y))).sum) := by
  induction rates with
  | nil => simp [keep,total_zero]
  | cons i is ih =>
    have more := ih (fun j h => ok _ (List.mem_cons_of_mem _ h))
    have first := one_rate done l f p ub s atRow x able i (ok _ (by simp))
    simp only [List.map_cons,List.sum_cons,keep_ADD,total_add]
    omega


private theorem priced (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (p : Data G m z) (pr : PureRows G) (bound : CapDoubles G cap)
    (s : V → Cell) (a : ∀ x, At G x (s x).base) (x : V)
    {b : Nat → Int → Nat} {P : Prices}
    (able : degree G x = Reduction.bareDegree G x → r < low G x → Colourable (inherited G (highExterior G x)))
    (good : checkOne r m z cap b P (Selection.width G) (s x) = true) :
    term P (s x).base ≤ Exterior41.total (fun y => keep (Reduction.Bare G x y) (Wide37.cost b (s x) (s y))) := by
  simp only [checkOne,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at good
  let c := fun y => (s y).base
  let add := ((s x).rates.map (vertex m z (Selection.width G) (c x))).sum
  have base := vertex_bound (P := shift P add) f done stop p pr l (Int.le_refl _) c a x able good.2
  have extra := all_rates done l f p (Int.le_refl _) c a x able (s x).rates good.1
  have busyPay := contacts f stop p.hi bound b c a x
  have adj : term (shift P add) (c x) = term P (c x) + add := by
    simp only [term,Five36.Sloped.shift]
    split <;> (try split) <;> omega
  rw [adj] at base
  simp only [Wide37.cost,Wide36.cost,keep_ADD,total_add]
  unfold add c at *
  omega

theorem contradiction (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (p : Data G m z) (pr : PureRows G) (bound : CapDoubles G cap)
    {lo hi : Int} (lb : lo ≤ Selection.width G) (ub : Selection.width G ≤ hi)
    (ok : Band m z cap lo hi) : False := by
  obtain ⟨P₀,b,k,reg,vc,hp⟩ := ok
  simp only [cellsOk,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at vc
  obtain ⟨⟨⟨⟨lp,up⟩,dom⟩,left⟩,right⟩ := vc
  let P := tilt P₀ k (Selection.width G)
  have positive := pos_check (P := P₀) (k := k) lb ub lp up
  simp only [pairOk,List.all_eq_true,decide_eq_true_eq] at hp
  have existsCell (x : V) : ∃ s ∈ reg, At G x s.base := by
    have list : (reg.map Cell.base).map Row.tag = tags := by rw [List.map_map]; exact dom
    obtain ⟨r,mem,atRow⟩ := covers f stop done p list x
    obtain ⟨s,inS,rfl⟩ := List.mem_map.mp mem
    exact ⟨s,inS,atRow⟩
  let s := fun x => Classical.choose (existsCell x)
  let c := fun x => (s x).base
  have mem (x) : s x ∈ reg := (Classical.choose_spec (existsCell x)).1
  have a (x) : At G x (c x) := (Classical.choose_spec (existsCell x)).2
  have pay (x : V) : term P (c x) ≤ Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (Wide37.cost b (s x) (s y))) := by
    have one := line_check (P := P₀) (s := s x) (k := k) lb ub (left _ (mem x)) (right _ (mem x))
    exact priced l f stop done p pr bound s a x (fun _ h => p.able x h) one
  have total := Exterior41.total_le pay
  have := term_total p P c a
  have bad := antisymm_total (G := G) (fun x y => Wide37.cost b (s x) (s y))
    (fun x y => hp _ (mem x) _ (mem y))
  have pos : 0 < 29*P.a + (38-(m:Int))*P.h + (m:Int)*P.mx +
      (P.m:Int)*z + (P.w:Int)*Selection.width G := positive
  omega

end Erdos151.Order67.Master.Wide38
