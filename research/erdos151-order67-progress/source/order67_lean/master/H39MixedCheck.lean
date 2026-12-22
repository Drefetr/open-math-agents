import order67_lean.master.H39MixedBound
import order67_lean.master.H39MixedLinear
import order67_lean.master.H39MixedSlope

namespace Erdos151.Order67.Master.H39Mixed
open Five36 (Prices Row At term tags)
open Five36.Sloped (Rate shift edge)
open Reduction Exterior41 LowerPrices Lower33
open PurePrices (antisymm_total)
open scoped Classical
open private keep_ADD keep_MUL keep_NEG sum_neg from order67_lean.master.PurePrices
variable {G : Host} {w z : Int} {top : Nat}

private theorem keep_sub (P : Prop) (a b : Int) : keep P (a-b) = keep P a - keep P b := by
  by_cases h : P <;> simp [keep,h]

private theorem one_rate (l : Lower) (f : Facts G) (p : Data G z top) (fl : WitnessCore.OrderFloor G 28)
    (ub : Selection.width G ≤ w)
    (s : V → Row) (atRow : ∀ x, At G x (s x)) (x : V) (i : Rate) (ok : allowed top (s x) i) :
    0 ≤ vertex w (s x) i + Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (edge (s y) i)) := by
  obtain ⟨hi,pure,early,lo,uv,nv,left,right⟩ := ok
  have hx : high G x := by change 6 ≤ Reduction.bareDegree G x; rw [← (atRow x).bare];exact hi
  have hits (y : V) : (s y).b-(s y).t = Selection.r G y := by
    rw [(atRow y).bare,(atRow y).high,Initial34.ht]
    have := Initial34.br p.s.part y
    omega
  have hit : 1 ≤ Selection.r G x := by rw [← hits]; omega
  rw [(atRow x).deg] at left right
  rw [(atRow x).deg,(atRow x).bare] at pure
  have charge := slope l f p fl x hx pure hit _ _ _ _ uv nv left right
  have width := Int.mul_le_mul_of_nonneg_left ub nv
  have mass : Exterior41.total (fun y => keep (Reduction.Bare G x y) (edge (s y) i)) =
      (i.price:Int) * (-(2*i.v*neighbours (Selection.bareNet G)
        (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) -
      2*(i.u-i.v)*neighbours (Selection.bareNet G)
        (fun y => (Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x) := by
    have ds (y : V) := (atRow y).deg
    have bs (y : V) := (atRow y).bare
    simp only [edge,hits,ds,keep_sub,keep_MUL,keep_NEG,total_sub,total_mul,sum_neg,
      neighbours,Selection.bareNet]
    simp only [bs]
  rw [mass]
  simp only [vertex,hits,(atRow x).deg,← Int.mul_add]
  apply Int.mul_nonneg (Int.natCast_nonneg _)
  rw [Int.mul_sub i.v,Int.mul_sub (i.u-i.v),← Int.mul_assoc i.v 2,← Int.mul_assoc (i.u-i.v) 2,
    Int.mul_comm i.v 2,Int.mul_comm (i.u-i.v) 2] at charge
  omega

private theorem all_rates (l : Lower) (f : Facts G) (p : Data G z top) (fl : WitnessCore.OrderFloor G 28)
    (ub : Selection.width G ≤ w)
    (s : V → Row) (atRow : ∀ x, At G x (s x)) (x : V) (rates : List Rate)
    (ok : ∀ i ∈ rates, allowed top (s x) i) :
    0 ≤ (rates.map (vertex w (s x))).sum + Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (rates.map (edge (s y))).sum) := by
  induction rates with
  | nil => simp [keep,total_zero]
  | cons i is ih =>
    have more := ih (fun j h => ok _ (List.mem_cons_of_mem _ h))
    have first := one_rate l f p fl ub s atRow x i (ok _ (by simp))
    simp only [List.map_cons,List.sum_cons,keep_ADD,total_add]
    omega


theorem exclude {lo hi : Int} (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (p : Data G z top) (fl : WitnessCore.OrderFloor G 28)
    (lb : lo ≤ Selection.width G) (ub : Selection.width G ≤ hi)
    (prices : Band z top lo hi) : False := by
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have pr := (contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩).pure
  obtain ⟨P,k,cells,ok,pairs⟩ := prices
  simp only [cellsOk,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨lp,up⟩,dom⟩,a⟩,b⟩ := ok
  let D := tilt P k (Selection.width G)
  have hp : 0 < pos z P k (Selection.width G) := pos_check (P := P) (k := k) lb ub lp up
  have one (t) (m : t ∈ cells) : checkOne top D (Selection.width G) t = true :=
    line_check (P := P) (k := k) (s := t) lb ub (a _ m) (b _ m)
  have existsCell (x : V) : ∃ s ∈ cells, At G x s.base := by
    have list : (cells.map Cell.base).map Row.tag = tags := by rw [List.map_map]; exact dom
    obtain ⟨row,mem,atRow⟩ := covers f stop done p list x
    obtain ⟨s,inS,rfl⟩ := List.mem_map.mp mem
    exact ⟨s,inS,atRow⟩
  let s := fun x => Classical.choose (existsCell x)
  let v := fun x => (s x).base
  have mem (x) : s x ∈ cells := (Classical.choose_spec (existsCell x)).1
  have atx (x) : At G x (v x) := (Classical.choose_spec (existsCell x)).2
  have priced (x : V) : term D (v x) ≤ Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (cost top (s x) (s y))) := by
    have good := one _ (mem x)
    simp only [checkOne,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at good
    let m := ((s x).rates.map (vertex (Selection.width G) (v x))).sum + ((s x).mixed:Int)
    have base := row_bound (P := shift D m) f stop p.few done p.s.part p pr l fl (Int.le_refl _) v atx x good.2
    have extra := all_rates l f p fl (Int.le_refl _) v atx x (s x).rates good.1
    have adj : term (shift D m) (v x) = term D (v x) + m := by
      simp only [term,Five36.Sloped.shift]
      split <;> [split <;> omega; omega]
    rw [adj] at base
    have one := single p x (s x).mixed
    have bs (y : V) : (s y).base.b = Reduction.bareDegree G y := (atx y).bare
    have ds (y : V) : (s y).base.d = degree G y := (atx y).deg
    simp only [cost,bs,ds,keep_sub,keep_ADD,total_sub,total_add]
    unfold m v at *
    omega
  have total := Exterior41.total_le priced
  have := term_total p D v atx
  simp only [pairOk,List.all_eq_true,decide_eq_true_eq] at pairs
  have bad := antisymm_total (G := G) (fun x y => cost top (s x) (s y))
    (fun x y => pairs _ (mem x) _ (mem y))
  change 0 < 28*D.a + 38*D.h + D.mx + (D.m:Int)*(224+z) + (D.w:Int)*Selection.width G at hp
  omega

end Erdos151.Order67.Master.H39Mixed
