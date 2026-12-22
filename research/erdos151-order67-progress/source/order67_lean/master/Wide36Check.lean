import order67_lean.master.Wide36Bound
import order67_lean.master.Wide36Linear

/-! Sum the second-deletion prices. The mixed neighbour correction
counts only actual bare neighbours of a pure root. -/
namespace Erdos151.Order67.Master.Wide36
open Five36 (Prices Row At)
open Five36.Sloped (Cell Rate shift)
open Small35 (low)
open Reduction Exterior41 LowerPrices Lower33
open PurePrices (antisymm_total)
open scoped Classical
open private keep_ADD keep_MUL keep_NEG sum_neg from order67_lean.master.PurePrices
variable {G : Host} {w : Int} {ia m : Nat}

private theorem keep_sub (P : Prop) (a b : Int) : keep P (a-b) = keep P a - keep P b := by
  by_cases h : P <;> simp [keep,h]


private theorem hit_count (G : Host) (x : V) (c : Int) :
    Exterior41.total (fun y => keep (Reduction.Bare G x y)
      (if 6 ≤ Reduction.bareDegree G y ∧ degree G y ≠ Reduction.bareDegree G y then c else 0)) =
      (hits G x:Int)*c := by
  unfold hits into
  rw [← total_keep]
  apply total_congr
  intro y
  change keep _ _ = keep (mixed G y ∧ Reduction.Bare G x y) _
  unfold keep mixed high core
  split <;> split <;> simp_all

private theorem one_rate (done : Complete G) (l : Lower) (f : Facts G) (p : Data G ia m)
    (ub : Selection.width G ≤ w)
    (s : V → Row) (atRow : ∀ x, At G x (s x)) (x : V) (i : Rate) (ok : allowed ia (s x) i) :
    0 ≤ vertex ia m w (s x) i + Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (edge (s y) i)) := by
  obtain ⟨hi,pure,lo,uv,nv,left,right⟩ := ok
  have hitsEq (y : V) : (s y).b-(s y).t = low G y := by
    rw [(atRow y).bare,(atRow y).high,Initial34.ht]
    rfl
  have hit : ia < low G x := by rw [← hitsEq]; omega
  rw [(atRow x).deg] at left right
  rw [(atRow x).deg,(atRow x).bare] at pure
  have charge := slope l f done p x pure hit _ _ _ _ uv nv left right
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

private theorem all_rates (done : Complete G) (l : Lower) (f : Facts G) (p : Data G ia m)
    (ub : Selection.width G ≤ w)
    (s : V → Row) (atRow : ∀ x, At G x (s x)) (x : V) (rates : List Rate)
    (ok : ∀ i ∈ rates, allowed ia (s x) i) :
    0 ≤ (rates.map (vertex ia m w (s x))).sum + Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (rates.map (edge (s y))).sum) := by
  induction rates with
  | nil => simp [keep,total_zero]
  | cons i is ih =>
    have more := ih (fun j h => ok _ (List.mem_cons_of_mem _ h))
    have first := one_rate done l f p ub s atRow x i (ok _ (by simp))
    simp only [List.map_cons,List.sum_cons,keep_ADD,total_add]
    omega


theorem contradiction (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (p : Data G ia m) (pr : PureRows G)
    {lo hi : Int} (lb : lo ≤ Selection.width G) (ub : Selection.width G ≤ hi)
    (ok : Band ia m lo hi) : False := by
  obtain ⟨P₀,δ,k,cells,vc,hp⟩ := ok
  simp only [cellsOk,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at vc
  obtain ⟨⟨⟨⟨lp,up⟩,dom⟩,a⟩,b⟩ := vc
  let P := tilt P₀ k (Selection.width G)
  have positive := pos_check (P := P₀) (k := k) lb ub lp up
  have one (s) (h : s ∈ cells) : checkOne ia m P δ (Selection.width G) s = true :=
    line_check (P := P₀) (s := s) (k := k) lb ub (a s h) (b s h)
  simp only [pairOk,List.all_eq_true,decide_eq_true_eq] at hp
  have existsCell (x : V) : ∃ s ∈ cells, At G x s.base := by
    have list : (cells.map Cell.base).map Row.tag = tags := by rw [List.map_map]; exact dom
    obtain ⟨r,mem,atRow⟩ := covers f stop done p list x
    obtain ⟨s,inS,rfl⟩ := List.mem_map.mp mem
    exact ⟨s,inS,atRow⟩
  let s := fun x => Classical.choose (existsCell x)
  let r := fun x => (s x).base
  have mem (x) : s x ∈ cells := (Classical.choose_spec (existsCell x)).1
  have a (x) : At G x (r x) := (Classical.choose_spec (existsCell x)).2
  have priced (x : V) : term P δ (r x) ≤ Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (cost (s x) (s y))) := by
    have good := one _ (mem x)
    simp only [checkOne,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at good
    let add := ((s x).rates.map (vertex ia m (Selection.width G) (r x))).sum
    have base := vertex_bound (P := shift P add) (δ := δ) f done stop p pr l (Int.le_refl _) r a x good.2
    have extra := all_rates done l f p (Int.le_refl _) r a x (s x).rates good.1
    have adj : term (shift P add) δ (r x) = term P δ (r x) + add := by
      simp only [term,Five36.Sloped.shift]
      split <;> split <;> omega
    rw [adj] at base
    simp only [cost,keep_ADD,total_add]
    unfold add r at *
    omega
  have total := Exterior41.total_le priced
  have := term_total f p P δ r a
  have bad := antisymm_total (G := G) (fun x y => cost (s x) (s y))
    (fun x y => hp _ (mem x) _ (mem y))

  have pos : 0 < 31*P.a + (ia:Int)*δ + (36-(m:Int))*P.h + (m:Int)*P.mx +
      (P.m:Int) * (8*(31-(ia:Int))+30) + (P.w:Int)*Selection.width G := positive
  omega

end Erdos151.Order67.Master.Wide36
