import Order67ThirteenHighTenExteriorHistogramCoverage
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Interpret a degree histogram as a finite sum over the physical eight neighbours. -/
namespace Erdos151.Order67.EightExterior
open Finset
open scoped Classical

noncomputable def histogram {V : Type*} (P : Finset V) (d : V → Nat) : Histogram :=
  ⟨(P.filter fun y => d y=1).card,(P.filter fun y => d y=2).card,
   (P.filter fun y => d y=3).card,(P.filter fun y => d y=4).card,(P.filter fun y => d y=5).card⟩

theorem histogram_dot {V : Type*} (P : Finset V) (d f : V → Nat) (w : Nat → Nat)
    (hd : ∀ y∈P, 1≤d y ∧ d y≤5) (hf : ∀ y∈P, f y=w (d y)) :
    (histogram P d).dot w=∑ y∈P,f y := by
  classical
  have group (k : Nat) : (P.filter fun y => d y=k).card*w k = ∑ y∈P,if d y=k then w k else 0 := by
    rw [←sum_filter,sum_const,smul_eq_mul]
  simp only [histogram,Histogram.dot,group,←sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  obtain ⟨hlo,hhi⟩ := hd y hy
  rw [hf y hy]
  interval_cases h : d y <;> simp

theorem eight_grade_twenty_six_impossible {V : Type*} (P : Finset V) (d g l : V → Nat)
    (hsize : P.card=8) (hd : ∀ y∈P, 1≤d y ∧ d y≤5) (hD : (∑ y∈P,d y)≤21)
    (hg : ∀ y∈P, g y≤10) (hl : ∀ y∈P, l y≤13)
    (hGrade : 26≤∑ y∈P,(g y-5)) (hLow : 60≤∑ y∈P,l y)
    (hRow : ∀ (p q : Bool), (hasTerminal (histogram P d) 8=true → p=true) →
      (hasTerminal (histogram P d) 9=true → q=true) → ∀ y∈P,rowOK (d y) (g y) (l y) p q=true) : False := by
  classical
  let h := histogram P d
  have size := histogram_dot P d (fun _ => 1) (fun _ => 1) hd (fun _ _ => rfl)
  change h.one*1+h.two*1+h.three*1+h.four*1+h.five*1 = _ at size
  simp only [mul_one,sum_const,smul_eq_mul,hsize] at size
  have tot : h.total ≤ 21 := (histogram_dot P d d id hd (fun _ _ => rfl)).le.trans hD
  obtain ⟨i,p,q,hi,hv⟩ := all_eight_exterior_histograms h (by omega) tot
  simp only [Valid,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hv
  have rows := hRow p q
    (fun hp => hv.1.1.resolve_right (by change ¬hasTerminal (histogram P d) 8=false; rw [hp]; decide))
    (fun hq => hv.1.2.resolve_right (by change ¬hasTerminal (histogram P d) 9=false; rw [hq]; decide))
  have lim := sum_le_sum (s:=P) (fun y hy =>
    row_score_le_cap hi (hd y hy).2 (hg y hy) (hl y hy) (rows y hy))
  have dot := histogram_dot P d (fun y => rowCap i p q (d y)) (rowCap i p q) hd (fun _ _ => rfl)
  change _ ≤ ∑ y∈P,rowCap i p q (d y) at lim
  rw [←dot] at lim
  simp only [rowScore,sum_add_distrib,←mul_sum] at lim
  have gmul := Nat.mul_le_mul_left (weight i) hGrade
  have lmul := Nat.mul_le_mul_left (lowWeight i) hLow
  have strict := hv.2
  change h.dot (rowCap i p q)<_ at strict
  change _ ≤ h.dot (rowCap i p q) at lim
  omega

#print axioms histogram_dot
#print axioms eight_grade_twenty_six_impossible
end Erdos151.Order67.EightExterior