import order67_lean.master.FlexTransfer

/-! Lift each deletion comparison to a row inequality using the actual
neighbour link surplus and the upper endpoint of the triangle surplus. -/
namespace Erdos151.Order67.Master.Spend34.Sloped.Flex
open Reduction Exterior41 LowerPrices Lower33 PurePrices
open scoped Classical
open private many_bound from order67_lean.lowerprices.Pure
open private clip from order67_lean.master.Spend34
open private keep_ADD keep_MUL keep_NEG sum_neg At.index from order67_lean.master.PurePrices
open private keep_sub from order67_lean.master.SlopeCheck34
variable {G : Host} {e w u : Int}

theorem row_total (f : Facts G) (done : Complete G) (part : Initial34.Partition G)
    (hi : Reduction.highCount G = 34) (p : Exterior G) (pr : PureRows G)
    (root : RowBound G) (ub : Selection.width G = w) (up : rho G ≤ u)
    (s : V → Row) (a : ∀ x, At G x (s x)) (x : V)
    (rt : (s x).root = 0 ∨ 6 ≤ (s x).b) (cl : (s x).clip = 0 ∨ 10 ≤ (s x).b ∧ (s x).b ≤ 13)
    (pri : ∀ i ∈ (s x).priv, LowerPrices.allowed (s x).index i = true) :
    0 ≤ 2*(Spend34.value false w (s x) +
        Exterior41.total (fun y => keep (Reduction.Bare G x y) (charge (s x) (s y)))) +
      (if (s x).t < (s x).b then ((s x).root:Int) else 0) *
        (u-neighbours (Selection.bareNet G) (k G) x) := by
  have nonroot : 0 ≤ 2*(((s x).root : Int) *
        (w - fee false (s x).d ((s x).b-(s x).t) -
        2*neighbours (Selection.bareNet G) (fun y => (degree G y : Int) + Reduction.bareDegree G y) x)) +
      (if (s x).t < (s x).b then ((s x).root:Int) else 0) *
        (u-neighbours (Selection.bareNet G) (k G) x) := by
    rcases rt with zero|big
    · simp [zero]
    have hx : high G x := by change 6 ≤ Reduction.bareDegree G x; rw [← (a x).bare];exact big
    have hit : (s x).b-(s x).t = Selection.r G x := by
      rw [(a x).bare,(a x).high,Initial34.ht]
      have := Initial34.br part x
      omega
    rw [(a x).deg,hit,← Int.mul_assoc,Int.mul_comm 2,Int.mul_assoc]
    have raw := root x hx
    rw [ub] at raw
    by_cases pos : (s x).t < (s x).b
    · rw [if_pos pos,← Int.mul_add]
      apply Int.mul_nonneg (Int.natCast_nonneg _)
      rw [if_pos (show 0 < Selection.r G x by omega)] at raw
      omega
    rw [if_neg pos,Int.zero_mul,Int.add_zero]
    apply Int.mul_nonneg (Int.natCast_nonneg _)
    rw [if_neg (show ¬ 0 < Selection.r G x by omega)] at raw
    omega
  have nonclip : 0 ≤ ((s x).clip : Int) *
      (privateContact G x - floor (s x).b (s x).t) := by
    rcases cl with zero|⟨big,_⟩
    · simp [zero]
    apply Int.mul_nonneg (by omega)
    rw [(a x).bare] at big ⊢
    rw [(a x).high]
    have := clip f done part p pr x big
    omega
  rw [At.index (a x) part] at pri
  have nonpriv := many_bound pr x (s x).priv pri
  rw [hi] at nonpriv
  have bs (y : V) := (a y).bare
  have ts (y : V) := (a y).high
  have ds (y : V) := (a y).deg
  have is (y : V) := At.index (a y) part
  have mass : Exterior41.total (fun y => keep (Reduction.Bare G x y) (charge (s x) (s y))) =
      -((highBare G x : Int) * (s x).highRate +
        ((Reduction.bareDegree G x : Int) - highBare G x) * (s x).lowRate) +
      ((s x).root : Int) * (-(2*neighbours (Selection.bareNet G)
        (fun y => (degree G y : Int) + Reduction.bareDegree G y) x)) +
      ((s x).clip : Int) * Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (2 * ((Reduction.bareDegree G y:Int) - highBare G y))) +
      Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (((s x).priv.map fun i => (i.price : Int)*privateB (key G x) (key G y) i).sum)) := by
    simp only [charge,bs,ts,ds,is,keep_ADD,keep_MUL,keep_NEG,total_add,total_mul,sum_neg,
      bare_total,neighbours,Selection.bareNet]
  rw [mass]
  unfold privateContact at nonclip
  rw [hi] at nonclip
  unfold Spend34.value
  simp only [bs,ts,ds,is,Int.mul_sub,Int.mul_add,Int.mul_neg] at nonroot nonclip ⊢
  omega

private theorem one_rate (part : Initial34.Partition G) (bound : SlopeBound G)
    (eq : exc (J G) = e) (ub : Selection.width G = w) (up : rho G ≤ u)
    (s : V → Row) (atRow : ∀ x, At G x (s x)) (x : V) (i : Rate) (ok : allowed (s x) i) :
    0 ≤ 2*(Sloped.vertex e w (s x) i + Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (edge (s y) i))) + (i.price:Int)*i.u*(u-neighbours (Selection.bareNet G) (k G) x) := by
  obtain ⟨hi,lo,uv,nv,left,right⟩ := ok
  have hx : high G x := by change 6 ≤ Reduction.bareDegree G x; rw [← (atRow x).bare];exact hi
  have hits (y : V) : (s y).b-(s y).t = Selection.r G y := by
    rw [(atRow y).bare,(atRow y).high,Initial34.ht]
    have := Initial34.br part y
    omega
  have hit : 0 < Selection.r G x := by rw [← hits]; omega
  rw [(atRow x).deg] at left right
  have charge := bound x hx hit _ _ _ _ uv nv left right
  rw [eq,ub] at charge
  have inc := Int.mul_le_mul_of_nonneg_left up (show 0 ≤ i.u by omega)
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
  simp only [Sloped.vertex,hits,(atRow x).deg,← Int.mul_add]
  rw [← Int.mul_assoc 2,Int.mul_comm 2,Int.mul_assoc,Int.mul_assoc (i.price:Int) i.u,← Int.mul_add]
  apply Int.mul_nonneg (Int.natCast_nonneg _)
  rw [Int.mul_sub i.v,Int.mul_sub (i.u-i.v),← Int.mul_assoc i.v 2,← Int.mul_assoc (i.u-i.v) 2,
    Int.mul_comm i.v 2,Int.mul_comm (i.u-i.v) 2] at charge
  rw [Int.mul_sub i.u] at charge ⊢
  omega

theorem rates_total (part : Initial34.Partition G) (bound : SlopeBound G)
    (eq : exc (J G) = e) (ub : Selection.width G = w) (up : rho G ≤ u)
    (s : V → Row) (atRow : ∀ x, At G x (s x)) (x : V) (rates : List Rate)
    (ok : ∀ i ∈ rates, allowed (s x) i) :
    0 ≤ 2*((rates.map (Sloped.vertex e w (s x))).sum + Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (rates.map (edge (s y))).sum)) +
      (rates.map (fun i => (i.price:Int)*i.u)).sum * (u-neighbours (Selection.bareNet G) (k G) x) := by
  induction rates with
  | nil => simp [keep,total_zero]
  | cons i is ih =>
    have more := ih (fun j h => ok _ (List.mem_cons_of_mem _ h))
    have first := one_rate part bound eq ub up s atRow x i (ok _ (by simp))
    simp only [List.map_cons,List.sum_cons,keep_ADD,total_add,Int.add_mul]
    omega

end Erdos151.Order67.Master.Spend34.Sloped.Flex
