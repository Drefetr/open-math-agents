import order67_lean.master.CapData36
import order67_lean.master.SlopeUse36

/-! Apply the same contact price without any assumption of colourability
after deleting a vertex. The comparison coefficient is zero at every row. -/
namespace Erdos151.Order67.Master.Spend36.Sloped
open Reduction Exterior41 Lower33 LowerPrices PurePrices
open scoped Classical
open private many_bound from order67_lean.lowerprices.Pure
open private covers clip term_total from order67_lean.master.SlopeUse36
open private keep_ADD keep_MUL keep_NEG sum_neg At.index from order67_lean.master.PurePrices
variable {G : Host}

private theorem base_row (f : Facts G) (done : Complete G) (part : Initial34.Partition G)
    (hi : Reduction.highCount G = 36) (p : Exterior G) (pr : PureRows G)
    (s : V → Row) (a : ∀ x, At G x (s x)) (x : V)
    (rt : (s x).root = 0) (cl : (s x).clip = 0 ∨ 10 ≤ (s x).b ∧ (s x).b ≤ 13)
    (pri : ∀ i ∈ (s x).priv, LowerPrices.allowed (s x).index i = true) :
    0 ≤ value 0 0 0 (s x) +
      Exterior41.total (fun y => keep (Reduction.Bare G x y) (charge (s x) (s y))) := by
  have nonroot : 0 ≤ ((s x).root : Int) *
      ((0 : Int) - feeAt 0 0 (s x).d ((s x).b-(s x).t) -
        2*neighbours (Selection.bareNet G) (fun y => (degree G y : Int) + Reduction.bareDegree G y) x) := by
    simp [rt]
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


private theorem cap_bound (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 36) (p : Exterior G) (pr : PureRows G)
    (P : Prices) (q : Nat) (hp : checkCap P q = true) :
    31*P.a + 36*P.h + P.m * (248 + exc (J G)) + P.w * Selection.width G + (q:Int)*debt G ≤ 0 := by
  simp only [checkCap,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at hp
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

    have row := one _ (mem x)
    obtain ⟨⟨⟨rt,cl⟩,pri⟩,bound⟩ := row
    have bill := base_row f done part h p pr s a x rt cl pri
    rw [(a x).bare] at bound
    by_cases y : high G x
    · have off := (part x).mpr y
      change 6 ≤ Reduction.bareDegree G x at y
      simp only [y,keep,off,if_true,if_false] at bound bill ⊢
      omega
    have on := Classical.byContradiction fun n => y ((part x).mp n)
    change ¬ 6 ≤ Reduction.bareDegree G x at y
    simp only [y,keep,on,if_true,if_false] at bound bill ⊢
    omega
  have total := Exterior41.total_le point
  rw [total_add,total_mul,← debt_eq,term_total f h p part P s a] at total
  have bad := antisymm_total (G := G) (fun x y => charge (s x) (s y))
    (fun x y => pairs _ (mem x) _ (mem y))
  exact Int.le_trans total bad


theorem width_debt36 (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 36) (p : Exterior G) :
    49*(Selection.width G - exc (J G)) + 170*debt G ≤ 70902 := by
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  obtain ⟨rows,ok⟩ := capPrice
  have bill := cap_bound f stop done h p src.pure _ _ ok
  dsimp at bill
  omega

end Erdos151.Order67.Master.Spend36.Sloped
