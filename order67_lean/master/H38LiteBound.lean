import order67_lean.master.H38LiteBusy
import order67_lean.master.H38LiteRows
import order67_lean.master.H38LiteRoot
import order67_lean.master.ShortSeven36

/-! Individual vertex prices for a single inactive low. -/
namespace Erdos151.Order67.Master.H38Lite
open Five36 (Prices Row At)
open Small35 (low)
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
open private many_bound from order67_lean.lowerprices.Pure
open private ten_contacts from order67_lean.master.ContactBounds
open private keep_ADD keep_MUL keep_NEG sum_neg from order67_lean.master.PurePrices
open PurePrices (floor bare_total antisymm_total)
variable {G : Host} {P : Prices} {u z : Int} {top : Nat}

private theorem clip (f : Facts G) (done : Complete G)
    (p : Data G z top) (pr : PureRows G) (x : V) (lo : 10 ≤ Reduction.bareDegree G x) :
    floor (Reduction.bareDegree G x) (highBare G x) ≤ privateContact G x := by
  have pure : degree G x = Reduction.bareDegree G x := p.pure x (show 6 ≤ Reduction.bareDegree G x by omega)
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

theorem row_bound (f : Facts G) (done : Complete G)
    (p : Data G z top) (pr : PureRows G)
    (l : Lower) (fl : WitnessCore.OrderFloor G 28)
    (ub : Selection.width G ≤ u)
    (s : V → Row) (q : V → Bool) (flag : ∀ x, q x = true ↔ Selection.inactive G x)
    (a : ∀ x, At G x (s x)) (x : V) (ok : checkRow top P u (s x) (q x) = true) :
    term P (s x) (q x) ≤ Exterior41.total (fun y => keep (Reduction.Bare G x y) (charge top (s x) (s y) (q y))) := by
  have hi := p.hi
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨rt,cl⟩,money⟩,pri⟩,bound⟩ := ok
  have nonroot : 0 ≤ ((s x).root : Int) *
      (factor top*u - fee top (s x).d ((s x).b-(s x).t) -
        (factor top*2)*neighbours (Selection.bareNet G) (fun y => (degree G y : Int) + Reduction.bareDegree G y) x +
        premium (s x).b (s x).t * neighbours (Selection.bareNet G) (fun y => if Selection.inactive G y then (1:Int) else 0) x) := by
    rcases rt with zero|big
    · simp [zero]
    apply Int.mul_nonneg (by omega)
    have pure := big.2.symm
    rw [(a x).bare,(a x).deg] at pure
    have hit : (s x).b-(s x).t = low G x := by rw [(a x).bare,(a x).high,Initial34.ht]; rfl
    rw [(a x).deg,hit]
    have small := p.level
    have h : high G x := by unfold high; rw [← (a x).bare]; exact big.1
    have lim := root_le f l fl p.hi p.size p.pure h
    unfold Small35.weight at lim
    rw [(a x).bare,(a x).high]
    simp only [factor,fee,if_pos small]
    omega
  have nonclip : 0 ≤ ((s x).clip : Int) *
      (privateContact G x - floor (s x).b (s x).t) := by
    rcases cl with zero|⟨big,_⟩
    · simp [zero]
    apply Int.mul_nonneg (by omega)
    rw [(a x).bare] at big ⊢
    rw [(a x).high]
    have := clip f done p pr x big
    omega
  let K := fun y => {key G y with a := decide (Reduction.bareDegree G y+8 ≤ degree G y)}
  have is (y : V) : index (s y) = K y := by
    simp only [index,(a y).bare,(a y).high,(a y).deg,K,key]
  rw [is] at pri
  have nonpriv := many_bound pr x (s x).priv pri
  rw [hi] at nonpriv
  have bs (y : V) := (a y).bare
  have ts (y : V) := (a y).high
  have ds (y : V) := (a y).deg
  have busy : 0 ≤ ((s x).single:Int) * (Exterior41.total (fun y => keep
      (Reduction.Bare G x y) (H38.credit (Reduction.bareDegree G y) (highBare G y))) -
      H38.debit (highBare G x)) := by
    rcases money with zero|twelve
    · simp [zero]
    apply Int.mul_nonneg (by omega)
    rw [bs] at twelve
    exact Int.sub_nonneg_of_le (estimate f p.pure p.few hi twelve)
  have mass : Exterior41.total (fun y => keep (Reduction.Bare G x y) (charge top (s x) (s y) (q y))) =
      -((highBare G x : Int) * (s x).highRate +
        ((Reduction.bareDegree G x : Int) - highBare G x) * (s x).lowRate) +
      ((s x).root : Int) * (-((factor top*2)*neighbours (Selection.bareNet G)
        (fun y => (degree G y : Int) + Reduction.bareDegree G y) x) +
        premium (s x).b (s x).t * neighbours (Selection.bareNet G) (fun y => if Selection.inactive G y then (1:Int) else 0) x) +
      ((s x).clip : Int) * Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (2 * ((Reduction.bareDegree G y:Int) - highBare G y))) +
      ((s x).single : Int) * Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (H38.credit (Reduction.bareDegree G y) (highBare G y))) +
      Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (((s x).priv.map fun i => (i.price : Int)*privateB (K x) (K y) i).sum)) := by
    simp only [charge,flag]
    simp only [bs,ts,ds,is,keep_ADD,keep_MUL,keep_NEG,total_add,total_mul,sum_neg,
      bare_total,neighbours,Selection.bareNet]
  rw [mass]
  unfold privateContact at nonclip
  rw [hi] at nonclip
  unfold value at bound
  simp only [privateV,privateB,key,Int.mul_sub] at nonpriv
  simp only [is,privateV,privateB,K,key] at bound ⊢
  simp only [bs,ts,ds,Int.mul_sub,Int.mul_add,Int.mul_neg] at bound nonroot nonclip busy ⊢
  omega

end Erdos151.Order67.Master.H38Lite
