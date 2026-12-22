import order67_lean.master.Wide36Rows
import order67_lean.master.Wide36Slope
import order67_lean.master.PurePrices

namespace Erdos151.Order67.Master.Wide36
open Five36 (Prices Row At)
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
open private many_bound from order67_lean.lowerprices.Pure
open private ten_contacts from order67_lean.master.ContactBounds
open private keep_ADD keep_MUL keep_NEG sum_neg from order67_lean.master.PurePrices
open LiveDeletion
open PurePrices (floor bare_total antisymm_total)
variable {G : Host} {P : Prices} {u δ : Int} {ia m : Nat}

theorem row_index (p : Data G ia m) {x : V} {s : Row} (h : At G x s) :
    index s = key G x := by
  simp only [index,key,h.bare,h.high,h.deg,p.on x]

private theorem keep_SUB (P : Prop) (a b : Int) : keep P (a-b) = keep P a - keep P b := by
  by_cases h : P <;> simp [keep,h]

theorem deletion (l : Lower) (f : Facts G) (p : Data G ia m)
    (x : V) (pure : degree G x = Reduction.bareDegree G x) :
    fee ia (degree G x) (Small35.low G x) +
      2 * neighbours (Selection.bareNet G) (fun y => (degree G y : Int) + Reduction.bareDegree G y) x
      ≤ Selection.width G := by
  rw [pure_neighbours pure]
  obtain ⟨r,L,_,_⟩ := completedLinks f.free
  have hl := high_link L x
  have width := high_width G x
  have z : degree (marked G) x = 0 := by have := pure; have := degree_split G x; omega
  simp [highLink,z] at hl
  have fees := Selection32.validReduced12 l.nine l.ten
  have size := high_exterior_size G x
  by_cases proper : Colourable (inherited G (highExterior G x))
  · have t := high_terminal (x := x) f.cap (fun _ h => h) proper (fees _)
    rw [show count (highExterior G x) = 66-degree G x-0 by omega] at t
    have val : minimum12 (degree G x) 0 ≤ residual G (highExterior G x) := by
      unfold minimum12
      omega
    unfold fee
    split <;> omega

  have live {P : Set67} (bad : ¬ Colourable (inherited G P)) {v : V} (a : active G v) :
      WitnessCore.live G P v := by
    obtain ⟨Q,w,h⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
    refine ⟨Q,w,h,?_⟩
    apply Classical.byContradiction
    intro no
    have := count_lt (S := support Q) (T := active G)
      (fun _ t => WitnessCore.support_sub_active w t) a no
    exact Nat.ne_of_lt this (f.span (Int.le_trans (Int.le_of_eq p.level) (by decide)) Q w)
  have miss : Small35.low G x ≤ ia := Nat.le_of_not_gt fun h => proper (admissible f p h)
  have sz : 0 < supportSize G := by
    obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
    have := f.floor Q w
    have := WitnessCore.order_le_supportSize w
    omega
  obtain ⟨y,hy⟩ := Weighted27.Ramsey.member (P := active G)
    (show 0 < supportSize G by omega)
  have ly := live proper hy
  have after : Colourable (inherited G (erase (highExterior G x) y)) := by
    apply Classical.byContradiction
    intro no
    exact (WitnessCore.live_subset (live no hy)).2 rfl
  have t := high_terminal (x := x) f.cap (fun _ e => e.1) after (fees _)
  have := size_step (WitnessCore.live_subset ly)
  obtain ⟨pay,cost,rem⟩ := pay_step f.free ly
  rw [show count (erase (highExterior G x) y) = 66-degree G x-1 by omega] at t
  have val : minimum12 (degree G x) 1 ≤ residual G (highExterior G x) := by
    unfold minimum12
    omega
  rw [fee,if_pos miss]
  omega

private theorem clip (f : Facts G) (done : Complete G)
    (stop : NoSigning G) (pr : PureRows G) (x : V) (lo : 10 ≤ Reduction.bareDegree G x) :
    floor (Reduction.bareDegree G x) (highBare G x) ≤ privateContact G x := by
  have pure : degree G x = Reduction.bareDegree G x := by
    apply Classical.byContradiction
    intro ne
    have := mark f.free stop x ne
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

theorem vertex_bound (f : Facts G) (done : Complete G) (stop : NoSigning G)
    (p : Data G ia m) (pr : PureRows G)
    (l : Lower) (ub : Selection.width G ≤ u)
    (s : V → Row) (a : ∀ x, At G x (s x)) (x : V) (ok : checkRow ia m P δ u (s x) = true) :
    term P δ (s x) ≤ Exterior41.total (fun y => keep (Reduction.Bare G x y) (charge (s x) (s y))) := by
  have hi := p.hi
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨rt,cl⟩,pri⟩,bound⟩ := ok
  have nonroot : 0 ≤ ((s x).root : Int) *
      (u - fee ia (s x).d ((s x).b-(s x).t) -
        2*neighbours (Selection.bareNet G) (fun y => (degree G y : Int) + Reduction.bareDegree G y) x) := by
    rcases rt with zero|big
    · simp [zero]
    apply Int.mul_nonneg (by omega)
    have pure := big.2.symm
    rw [(a x).bare,(a x).deg] at pure
    have hit : (s x).b-(s x).t = Small35.low G x := by
      rw [(a x).bare,(a x).high,Initial34.ht]
      rfl
    rw [(a x).deg,hit]
    have := deletion l f p x pure
    omega
  have nonclip : 0 ≤ ((s x).clip : Int) *
      (privateContact G x - floor (s x).b (s x).t) := by
    rcases cl with zero|⟨big,_⟩
    · simp [zero]
    apply Int.mul_nonneg (by omega)
    rw [(a x).bare] at big ⊢
    rw [(a x).high]
    have := clip f done stop pr x (by omega)
    omega
  rw [row_index p (a x)] at pri
  have nonpriv := many_bound pr x (s x).priv pri
  rw [hi] at nonpriv
  have bs (y : V) := (a y).bare
  have ts (y : V) := (a y).high
  have ds (y : V) := (a y).deg
  have is (y : V) := row_index p (a y)
  have mass : Exterior41.total (fun y => keep (Reduction.Bare G x y) (charge (s x) (s y))) =
      -((highBare G x : Int) * (s x).highRate +
        ((Reduction.bareDegree G x : Int) - highBare G x) * (s x).lowRate) +
      ((s x).root : Int) * (-(2*neighbours (Selection.bareNet G)
        (fun y => (degree G y : Int) + Reduction.bareDegree G y) x)) +
      ((s x).clip : Int) * Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (2 * ((Reduction.bareDegree G y:Int) - highBare G y))) -
      Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (if 6 ≤ Reduction.bareDegree G y ∧ degree G y ≠ Reduction.bareDegree G y
          then ((s x).single : Int) else 0)) +
      Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (((s x).priv.map fun i => (i.price : Int)*privateB (key G x) (key G y) i).sum)) := by
    simp only [charge,bs,ts,ds,is,keep_ADD,keep_SUB,total_sub,keep_MUL,keep_NEG,total_add,total_mul,sum_neg,
      bare_total,neighbours,Selection.bareNet]
  have one := single p x (s x).single
  rw [mass]
  unfold privateContact at nonclip
  rw [hi] at nonclip
  unfold value at bound
  simp only [bs,ts,ds,is,Int.mul_sub,Int.mul_add,Int.mul_neg] at bound nonroot nonclip ⊢
  omega

end Erdos151.Order67.Master.Wide36
