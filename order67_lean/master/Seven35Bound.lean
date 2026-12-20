import order67_lean.master.Seven35Geometry
import order67_lean.master.Five35Bound

namespace Erdos151.Order67.Master.Seven35
open Five35 (Prices Row tags term At)
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
open private many_bound from order67_lean.lowerprices.Pure
open private ten_contacts from order67_lean.master.ContactBounds
open private keep_ADD keep_MUL keep_NEG sum_neg from order67_lean.master.PurePrices
open PurePrices (floor bare_total antisymm_total)
variable {G : Host} {P : Prices} {u z : Int} {top : Nat}

private theorem keep_SUB (P : Prop) (a b : Int) : keep P (a-b) = keep P a - keep P b := by
  by_cases h : P <;> simp [keep,h]

theorem deletion (l : Lower) (tables : ShortTables) (f : Facts G) (p : Data G z top)
    (fl : WitnessCore.OrderFloor G 28) (dh : debt G ≤ 57) (sm : top ≤ 52)
    (x : V) (pure : degree G x = Reduction.bareDegree G x) :
    sevenFloor top (degree G x) (Selection.r G x) 0 +
      14 * neighbours (Selection.bareNet G) (fun y => (degree G y : Int) + Reduction.bareDegree G y) x ≤
    7 * Selection.width G + neighbours (Selection.bareNet G) (fun y => (Selection.r G y : Int)) x := by
  obtain ⟨r,L,_⟩ := completedLinks f.free
  have cost := seven_price f.free f.cap tables fl f.individual (by rw [p.size];decide) L
    (Selection32.validReduced12 l.nine l.ten) top p.level sm dh x
  have zero : degree (marked G) x = 0 := by have := degree_split G x; omega
  have aux : Selection.a G x = 0 := by
    have le : Selection.a G x ≤ degree (marked G) x := count_mono fun _ e => e.2
    omega
  have none : highLink G r x = 0 := by simp [highLink,zero]
  rw [aux,none] at cost
  rw [pure_neighbours pure,pure_neighbours pure]
  omega

private theorem clip (f : Facts G) (done : Complete G)
    (p : Data G z top) (pr : PureRows G) (x : V) (lo : 10 ≤ Reduction.bareDegree G x) :
    floor (Reduction.bareDegree G x) (highBare G x) ≤ privateContact G x := by
  have pure : degree G x = Reduction.bareDegree G x := by
    apply Classical.byContradiction
    intro ne
    have := p.s.mark x ((Five35.mixed_iff G x).mp ⟨by omega,ne⟩)
    have := degree_le f.free f.cap x
    have := degree_split G x
    omega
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

theorem vertex (f : Facts G) (done : Complete G) (part : Initial34.Partition G)
    (p : Data G z top) (pr : PureRows G)
    (l : Lower) (tables : ShortTables) (fl : WitnessCore.OrderFloor G 28) (dh : debt G ≤ 57) (sm : top ≤ 52)
    (ub : Selection.width G ≤ u)
    (s : V → Row) (a : ∀ x, At G x (s x)) (x : V) (ok : checkRow top P u (s x) = true) :
    term P (s x) ≤ Exterior41.total (fun y => keep (Reduction.Bare G x y) (charge (s x) (s y))) := by
  have hi := p.hi
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨rt,cl⟩,pri⟩,bound⟩ := ok
  have nonroot : 0 ≤ ((s x).root : Int) *
      (7*u - sevenFloor top (s x).d ((s x).b-(s x).t) 0 -
        14*neighbours (Selection.bareNet G) (fun y => (degree G y : Int) + Reduction.bareDegree G y) x +
        neighbours (Selection.bareNet G) (fun y => (Selection.r G y : Int)) x) := by
    rcases rt with zero|big
    · simp [zero]
    apply Int.mul_nonneg (by omega)
    have pure := big.2.symm
    rw [(a x).bare,(a x).deg] at pure
    have hit : (s x).b-(s x).t = Selection.r G x := by
      rw [(a x).bare,(a x).high,Initial34.ht]
      have := Initial34.br part x
      omega
    rw [(a x).deg,hit]
    have := deletion l tables f p fl dh sm x pure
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
  rw [(a x).index part] at pri
  have nonpriv := many_bound pr x (s x).priv pri
  rw [hi] at nonpriv
  have bs (y : V) := (a y).bare
  have ts (y : V) := (a y).high
  have ds (y : V) := (a y).deg
  have is (y : V) := (a y).index part
  have rr (y : V) : (s y).b-(s y).t = Selection.r G y := by
    rw [bs,ts,Initial34.ht]
    have := Initial34.br part y
    omega
  have mass : Exterior41.total (fun y => keep (Reduction.Bare G x y) (charge (s x) (s y))) =
      -((highBare G x : Int) * (s x).highRate +
        ((Reduction.bareDegree G x : Int) - highBare G x) * (s x).lowRate) +
      ((s x).root : Int) * (-(14*neighbours (Selection.bareNet G)
        (fun y => (degree G y : Int) + Reduction.bareDegree G y) x) +
        neighbours (Selection.bareNet G) (fun y => (Selection.r G y : Int)) x) +
      ((s x).clip : Int) * Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (2 * ((Reduction.bareDegree G y:Int) - highBare G y))) -
      Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (if 6 ≤ Reduction.bareDegree G y ∧ degree G y ≠ Reduction.bareDegree G y
          then ((s x).single : Int) else 0)) +
      Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (((s x).priv.map fun i => (i.price : Int)*privateB (key G x) (key G y) i).sum)) := by
    simp only [charge,rr]
    simp only [bs,ts,ds,is,keep_ADD,keep_SUB,total_sub,keep_MUL,keep_NEG,total_add,total_mul,sum_neg,
      bare_total,neighbours,Selection.bareNet]
  have one := single p x (s x).single
  rw [mass]
  unfold privateContact at nonclip
  rw [hi] at nonclip
  unfold value at bound
  simp only [bs,ts,ds,is,Int.mul_sub,Int.mul_add,Int.mul_neg] at bound nonroot nonclip ⊢
  omega

end Erdos151.Order67.Master.Seven35
