import order67_lean.master.Exterior37
import order67_lean.master.SlopeUse37

/-! Count both units lost at every deficient active vertex before
applying the two slopes of the comparison inequality. This form of
the argument in Exterior37 charges the actual active bare debt. -/
namespace Erdos151.Order67.Master.Spend37.Sloped
open Reduction Exterior41 Lower33 LowerPrices PurePrices
open scoped Classical
open private remove width retained_mass all_active from order67_lean.master.Exterior37
open private Erdos151.Order67.Master.Spend34.one from order67_lean.master.Slope34
open private keep_ADD keep_MUL keep_NEG sum_neg from order67_lean.master.PurePrices
open private keep_sub from order67_lean.master.SlopeCheck34
variable {G : Host} {x : V} {hit : Nat} {e w : Int}

theorem debt_mass (f : Facts G) (done : Complete G) (p : Exterior G) (off : ¬ active G x) :
    2 * mass (Trim.bare G) (stay G x) (highExterior G x) +
      mass (marked G) (stay G x) (highExterior G x) ≤
      540 - (2 * debt G - exc (J G)) - 2 * neighbours (Selection.bareNet G) (fun y =>
        (Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x := by
  have b := remove p off (F := Trim.bare G) (fun _ _ e => e.1)
  have m := remove p off (marked_sub G)
  have parity : twice (marked G) = 240 + exc (J G) := by
    unfold exc
    rw [orderJ f.free,p.exactMarks,p.size]
    omega
  have price : 2 * Exterior41.total (fun y => keep (active G y) (degree (Trim.bare G) y : Int)) +
      2 * debt G = (supportSize G : Int) * 10 := by
    unfold supportSize
    rw [debt_eq,← total_keep,← total_mul,← total_mul,← total_add]
    apply Exterior41.total_congr
    intro y
    change 2 * keep _ (Reduction.bareDegree G y : Int) + _ = _
    by_cases h : active G y <;> simp only [keep,h,if_true,if_false] <;> omega
  have marked_sum : Exterior41.total (fun y => keep (active G y) (degree (marked G) y : Int)) =
      twice (marked G) := by
    rw [← sum_degree]
    apply Exterior41.total_congr
    intro y
    by_cases h : active G y
    · exact if_pos h
    have := p.pure y h
    have := degree_split G y
    rw [keep,if_neg h]
    omega
  rw [p.size] at price
  have debit : 2 * neighbours G (fun y => (into (Trim.bare G) (active G) y : Int) +
        keep (active G y) (degree (Trim.bare G) y : Int)) x +
      neighbours G (fun y => (into (marked G) (active G) y : Int) +
        keep (active G y) (degree (marked G) y : Int)) x =
      2 * neighbours (Selection.bareNet G) (fun y =>
        (Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x := by
    rw [pure_neighbours (p.pure _ off),← neighbours_mul,← neighbours_mul,← neighbours_add]
    apply congrArg (fun w => neighbours G w x)
    funext y
    have z : into (marked G) (active G) y = degree (marked G) y :=
      Nat.le_antisymm (count_mono fun _ h => h.2)
        (count_mono fun _ h => ⟨pure_no_mark p.pure ((marked G).symm h),h⟩)
    rw [z]
    have := degree_split G y
    change 2 * ((Selection.r G y:Int) + keep _ (Reduction.bareDegree G y:Int)) + _ = _
    by_cases a : active G y
    · have := WitnessCore.active_low f.free f.cap a
      simp only [keep,if_pos a,if_neg (show ¬ 6 ≤ Reduction.bareDegree G y by omega)]
      omega
    have s : 6 ≤ Reduction.bareDegree G y := by
      rw [← p.pure y a]
      exact degree_ge f.free f.cap done y
    have := p.pure y a
    simp only [keep,if_neg a,if_pos s]
    omega
  omega

theorem debt_slope (l : Lower) (f : Facts G) (done : Complete G) (p : Exterior G)
    (hx : high G x) {D : Host} {c : Paint} {t : Int}
    (paint : Trim.Valid G (highExterior G x) D c)
    (paid : t ≤ 2*(mass (marked G) (highExterior G x) (highExterior G x) -
      mass D (highExterior G x) (highExterior G x)))
    (u v a b : Int) (uv : v ≤ u) (nv : 0 ≤ v)
    (ok : supports (66-degree G x) u a) (ok' : supports (66-degree G x) v b) :
    u*t + 2*(2*(30-(Selection.r G x:Int))*a + 2*((66-(degree G x:Int))-(30-(Selection.r G x:Int)))*b) ≤
      2*(v*(Selection.width G - 2*neighbours (Selection.bareNet G)
        (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) +
      (u-v)*(540-(2*debt G-exc (J G)) - 2*neighbours (Selection.bareNet G)
        (fun y => (Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x)) := by
  have off : ¬ active G x := fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hx
  let P := highExterior G x
  let C := stay G x
  have sub : ∀ y, C y → P y := fun _ h => h.2
  have sz := high_exterior_size G x
  have sz' : count P = 66-degree G x := by unfold P; omega
  have zero (i : Bool) := Erdos151.Order67.Master.Spend34.one l (Trim.ok paint i).triangleFree
    (high_comparison f.cap (x := x) (fun _ a => a) (Trim.ok paint i)) sub sz' ok ok'
  have total := Int.add_le_add (zero true) (zero false)
  have shuffle (r s t w : Int) : r+s+(t+w) = r+t+(s+w) := by omega
  rw [shuffle (v * _) ((u-v)*_) (v * _) ((u-v)*_),
    ← Int.mul_add,← Int.mul_add,Trim.side_mass paint,retained_mass paint sub] at total
  have nc : (count C : Int) = 30 - (Selection.r G x : Int) := by
    have := stay_size p off
    unfold C
    omega
  have nn : ((66 - degree G x : Nat) : Int) = 66 - (degree G x:Int) := by omega
  rw [nc,nn] at total
  have le := Int.add_le_add (Int.mul_le_mul_of_nonneg_left (width f p off) nv)
    (Int.mul_le_mul_of_nonneg_left (debt_mass f done p off) (Int.sub_nonneg_of_le uv))
  unfold residual at le
  have dbl (q : Int) : q+q = 2*q := by omega
  simp only [C,dbl] at total
  rw [all_active p x paint.sub] at total
  rw [all_active p x (F := marked G) (fun _ _ e => e)] at le
  have gain := Int.mul_le_mul_of_nonneg_left paid (Int.le_trans nv uv)
  rw [Int.mul_assoc 2 _ a,Int.mul_assoc 2 _ b]
  simp only [Int.mul_add,Int.mul_sub,Int.sub_mul,← Int.mul_assoc _ 2,Int.mul_comm _ 2] at total gain le ⊢
  simp only [Int.mul_assoc 2] at gain
  omega

def DebtBound (G : Host) (hit : Nat) : Prop :=
  ∀ x, high G x → hit ≤ Selection.r G x → ∀ u v a b : Int, v ≤ u → 0 ≤ v →
    supports (66-degree G x) u a → supports (66-degree G x) v b →
    2*(30-(Selection.r G x:Int))*a + 2*((66-(degree G x:Int))-(30-(Selection.r G x:Int)))*b ≤
      v*(Selection.width G - 2*neighbours (Selection.bareNet G)
        (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) +
      (u-v)*(540-(2*debt G-exc (J G)) - 2*neighbours (Selection.bareNet G)
        (fun y => (Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x)

theorem debt_plain (l : Lower) (f : Facts G) (done : Complete G) (p : Exterior G)
    (can : ∀ x, high G x → hit ≤ Selection.r G x → Colourable (inherited G (highExterior G x))) :
    Sloped.DebtBound G hit := by
  intro x hx met u v a b uv nv ok ok'
  obtain ⟨c,proper⟩ := can x hx met
  have := debt_slope l f done p hx (t := 0) (Trim.untrimmed proper) (by omega) u v a b uv nv ok ok'
  rw [Int.mul_zero] at this
  omega

private theorem one_debt_rate (part : Initial34.Partition G) (bound : DebtBound G hit)
    (low : e ≤ 2*debt G - exc (J G)) (ub : Selection.width G ≤ w)
    (s : V → Row) (atRow : ∀ x, At G x (s x)) (x : V) (i : Rate) (ok : allowed hit (s x) i) :
    0 ≤ Sloped.vertex e w (s x) i + Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (edge (s y) i)) := by
  obtain ⟨hi,lo,uv,nv,left,right⟩ := ok
  have hx : high G x := by change 6 ≤ Reduction.bareDegree G x; rw [← (atRow x).bare];exact hi
  have hits (y : V) : (s y).b-(s y).t = Selection.r G y := by
    rw [(atRow y).bare,(atRow y).high,Initial34.ht]
    have := Initial34.br part y
    omega
  have enough : hit ≤ Selection.r G x := by rw [← hits]; omega
  rw [(atRow x).deg] at left right
  have charge := bound x hx enough _ _ _ _ uv nv left right
  have saving := Int.mul_le_mul_of_nonneg_left low (Int.sub_nonneg_of_le uv)
  have width := Int.mul_le_mul_of_nonneg_left ub nv
  have mass : Exterior41.total (fun y => keep (Reduction.Bare G x y) (edge (s y) i)) =
      (i.price:Int) * (-(2*i.v*neighbours (Selection.bareNet G)
        (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) -
      2*(i.u-i.v)*neighbours (Selection.bareNet G)
        (fun y => (Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x) := by
    have ds (y : V) := (atRow y).deg
    have bs (y : V) := (atRow y).bare
    simp only [edge,Spend34.Sloped.edge,hits,ds,keep_sub,keep_MUL,keep_NEG,total_sub,total_mul,sum_neg,
      neighbours,Selection.bareNet]
    simp only [bs]
  rw [mass]
  simp only [Sloped.vertex,hits,(atRow x).deg,← Int.mul_add]
  apply Int.mul_nonneg (Int.natCast_nonneg _)
  rw [Int.mul_sub i.v,Int.mul_sub (i.u-i.v),← Int.mul_assoc i.v 2,← Int.mul_assoc (i.u-i.v) 2,
    Int.mul_comm i.v 2,Int.mul_comm (i.u-i.v) 2] at charge
  rw [Int.mul_sub (i.u-i.v) 540] at charge ⊢
  omega

theorem debt_rates (part : Initial34.Partition G) (bound : DebtBound G hit)
    (low : e ≤ 2*debt G - exc (J G)) (ub : Selection.width G ≤ w)
    (s : V → Row) (atRow : ∀ x, At G x (s x)) (x : V) (rates : List Rate)
    (ok : ∀ i ∈ rates, allowed hit (s x) i) :
    0 ≤ (rates.map (Sloped.vertex e w (s x))).sum + Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (rates.map (edge (s y))).sum) := by
  induction rates with
  | nil => simp [keep,total_zero]
  | cons i is ih =>
    have more := ih (fun j h => ok _ (List.mem_cons_of_mem _ h))
    have first := one_debt_rate part bound low ub s atRow x i (ok _ (by simp))
    simp only [List.map_cons,List.sum_cons,keep_ADD,total_add]
    omega

end Erdos151.Order67.Master.Spend37.Sloped
