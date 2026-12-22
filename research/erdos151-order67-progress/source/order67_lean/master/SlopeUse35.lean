import order67_lean.master.SlopeBill35

/-! Cover the actual vertices by the same row keys used in the pair
tests and lift both deletion charges at the actual width and excess. -/
namespace Erdos151.Order67.Master.Spend35.Sloped
open Reduction Exterior41 Lower33 LowerPrices PurePrices
open scoped Classical
open private many_bound from order67_lean.lowerprices.Pure
open private ten_contacts from order67_lean.master.ContactBounds
open private keep_ADD keep_MUL keep_NEG sum_neg At.index from order67_lean.master.PurePrices
open private keep_sub from order67_lean.master.SlopeCheck34
variable {G : Host} {e w u : Int} {hit miss : Nat} {P : Prices}

private theorem covers (f : Facts G) (stop : NoSigning G) (p : Exterior G)
    (part : Initial34.Partition G) (ok : P.rows.map Row.tag = tags) (x : V) :
    ∃ s ∈ P.rows, At G x s := by
  have top := degree_le f.free f.cap x
  have split := degree_split G x
  have t := highBare_le G x
  have line : (Reduction.bareDegree G x,highBare G x,degree G x) ∈ tags := by
    refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (show Reduction.bareDegree G x < 14 by omega),
      List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (show highBare G x < Reduction.bareDegree G x+1 by omega),?_⟩⟩
    by_cases low : Reduction.bareDegree G x ≤ 5
    · have a : active G x := Classical.byContradiction fun n =>
        Nat.not_le_of_gt ((part x).mp n) low
      have min := minJ f.free x a
      rw [p.exactMarks] at min
      rw [if_pos low]
      exact List.mem_map.mpr ⟨degree G x-Reduction.bareDegree G x-8,
        List.mem_range.mpr (by omega),by simp;omega⟩
    have off := (part x).mpr (show high G x from Nat.lt_of_not_ge low)
    have pure := p.pure x off
    have notbad : ¬ (Reduction.bareDegree G x = 13 ∧ highBare G x < 9) := by
      intro bad
      have := fourLow f.free f.cap stop x pure bad.1
      omega
    simp [low,notbad,pure]
  rw [← ok] at line
  obtain ⟨s,mem,h⟩ := List.mem_map.mp line
  simp only [Row.tag,Prod.mk.injEq] at h
  exact ⟨s,mem,h.1,h.2.1,h.2.2⟩

private theorem clip (f : Facts G) (done : Complete G) (part : Initial34.Partition G)
    (p : Exterior G) (pr : PureRows G) (x : V) (lo : 10 ≤ Reduction.bareDegree G x) :
    floor (Reduction.bareDegree G x) (highBare G x) ≤ privateContact G x := by
  have pure := p.pure _ ((part x).mpr (show high G x from by unfold high;omega))
  have top := degree_le f.free f.cap x
  unfold floor
  split
  · next h => exact (ten_contacts f.free f.cap done pure h).2
  have r := pr x pure (by omega)
  split
  · next h =>
      split
      · next h' => exact r.lift11 h (.inl h')
      exact r.floor11 h
  split
  · next h => exact r.floor12 h
  have d : Reduction.bareDegree G x = 13 := by omega
  have nn : 0 ≤ privateDeficit G x := by
    rw [← total_zero]
    apply Exterior41.total_le
    intro w
    unfold keep;split <;> omega
  have base := r.base
  rw [d,r.zero13 d] at base
  omega

private theorem term_total (f : Facts G) (hi : Reduction.highCount G = 35) (p : Exterior G)
    (part : Initial34.Partition G) (P : Prices) (s : V → Row) (a : ∀ x, At G x (s x)) :
    Exterior41.total (fun x => term P (s x)) =
      32*P.a + 35*P.h + P.m * (256+exc (J G)) + P.w * Selection.width G := by
  have h (x : V) : term P (s x) = keep (active G x) P.a + keep (high G x) P.h +
      P.m * (degree (marked G) x : Int) +
      P.w * ((degree G x:Int) + Reduction.bareDegree G x) := by
    have m : (degree G x:Int) - Reduction.bareDegree G x = degree (marked G) x := by
      have := degree_split G x
      omega
    unfold term
    rw [(a x).bare,(a x).deg,m]
    by_cases h : high G x
    · have off := (part x).mpr h
      change 6 ≤ Reduction.bareDegree G x at h
      simp [high,keep,h,off]
    have on := Classical.byContradiction fun n => h ((part x).mp n)
    change ¬ 6 ≤ Reduction.bareDegree G x at h
    simp [high,keep,h,on]
  have total : twice (marked G) = 256 + exc (J G) := by
    have sup := orderJ f.free
    have sz := p.size
    unfold exc
    rw [sup,p.exactMarks,sz]
    omega
  have sz := p.size
  unfold supportSize at sz
  change count (high G) = 35 at hi
  rw [total_congr h,total_add,total_add,total_add,total_keep,total_keep,total_mul,total_mul,
    sum_degree,total,sz,hi]
  rfl

private theorem base_row (f : Facts G) (done : Complete G) (part : Initial34.Partition G)
    (hi : Reduction.highCount G = 35) (p : Exterior G) (pr : PureRows G)
    (root : RootAt G hit miss) (ub : Selection.width G ≤ u)
    (s : V → Row) (a : ∀ x, At G x (s x)) (x : V)
    (rt : (s x).root = 0 ∨ 6 ≤ (s x).b) (cl : (s x).clip = 0 ∨ 10 ≤ (s x).b ∧ (s x).b ≤ 13)
    (pri : ∀ i ∈ (s x).priv, LowerPrices.allowed (s x).index i = true) :
    0 ≤ value hit miss u (s x) +
      Exterior41.total (fun y => keep (Reduction.Bare G x y) (charge (s x) (s y))) := by
  have nonroot : 0 ≤ ((s x).root : Int) *
      (u - feeAt hit miss (s x).d ((s x).b-(s x).t) -
        2*neighbours (Selection.bareNet G) (fun y => (degree G y : Int) + Reduction.bareDegree G y) x) := by
    rcases rt with zero|big
    · simp [zero]
    apply Int.mul_nonneg (by omega)
    have hx : high G x := by change 6 ≤ Reduction.bareDegree G x; rw [← (a x).bare];exact big
    have hxval : (s x).b-(s x).t = Selection.r G x := by
      rw [(a x).bare,(a x).high,Initial34.ht]
      have := Initial34.br part x
      omega
    rw [(a x).deg,hxval]
    have := root x hx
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
  unfold value
  simp only [bs,ts,ds,is,Int.mul_sub,Int.mul_add,Int.mul_neg] at nonroot nonclip ⊢
  omega

private theorem one_rate (part : Initial34.Partition G) (bound : PlainBound G hit)
    (low : e ≤ exc (J G)) (ub : Selection.width G ≤ w)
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
  rw [Int.mul_sub (i.u-i.v) 576] at charge ⊢
  omega

private theorem all_rates (part : Initial34.Partition G) (bound : PlainBound G hit)
    (low : e ≤ exc (J G)) (ub : Selection.width G ≤ w)
    (s : V → Row) (atRow : ∀ x, At G x (s x)) (x : V) (rates : List Rate)
    (ok : ∀ i ∈ rates, allowed hit (s x) i) :
    0 ≤ (rates.map (Sloped.vertex e w (s x))).sum + Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (rates.map (edge (s y))).sum) := by
  induction rates with
  | nil => simp [keep,total_zero]
  | cons i is ih =>
    have more := ih (fun j h => ok _ (List.mem_cons_of_mem _ h))
    have first := one_rate part bound low ub s atRow x i (ok _ (by simp))
    simp only [List.map_cons,List.sum_cons,keep_ADD,total_add]
    omega

end Erdos151.Order67.Master.Spend35.Sloped
