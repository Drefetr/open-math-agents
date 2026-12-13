import Order67ThirteenHighTenEqualityTerminal
import Order67ThirteenHighTenExteriorHistogramSum

namespace Erdos151.Order67.EightExterior
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

theorem equality_rows {V : Type*} (P : Finset V) (d g l : V → Nat)
    (hsize : P.card=8) (hd : ∀ y∈P, 1≤d y ∧ d y≤5) (hD : (∑ y∈P,d y)≤20)
    (hg : ∀ y∈P, g y≤10) (hl : ∀ y∈P, l y≤13)
    (hGrade : 25≤∑ y∈P,(g y-5)) (hLow : 60≤∑ y∈P,l y)
    (hRow : ∀ y∈P,rowOK (d y) (g y) (l y) (hasTerminal (histogram P d) 8)
      (hasTerminal (histogram P d) 9)=true) :
    (∀ y∈P, 1≤d y ∧ d y≤3 ∧ g y≤9) ∧
    (1≤(P.filter fun y => d y=3).card ∧ (P.filter fun y => d y=3).card≤2) ∧
    (∑ y∈P,d y)≤16+(P.filter fun y => d y=3).card ∧
    (P.filter fun y => g y=9).card≤2 ∧
    ∃ y∈P, g y=8 ∧ ((d y=2 ∧ 7≤l y) ∨ (d y=1 ∧ l y=7)) := by
  classical
  let h := histogram P d
  have sz := histogram_dot P d (fun _ => 1) (fun _ => 1) hd (fun _ _ => rfl)
  change h.one*1+h.two*1+h.three*1+h.four*1+h.five*1 = _ at sz
  simp only [mul_one,sum_const,smul_eq_mul,hsize] at sz
  have tot := histogram_dot P d d id hd (fun _ _ => rfl)
  change h.one*1+h.two*2+h.three*3+h.four*4+h.five*5 = _ at tot
  have no9 : hasTerminal h 9=false := by
    cases he : hasTerminal h 9 with
    | false => rfl
    | true => have := terminal_eight_structure h sz (by decide : 8≤9) he; omega
  change ∀ y∈P,rowOK (d y) (g y) (l y) (hasTerminal h 8) (hasTerminal h 9)=true at hRow
  rw [no9] at hRow
  have score (p : Bool) (hr : ∀ y∈P,rowOK (d y) (g y) (l y) p false=true)
      (i : Nat) (hi : i<3) :
      weight i*25+lowWeight i*60 ≤ h.dot (rowCap i p false) := by
    have lim := sum_le_sum (s:=P) (fun y hy =>
      row_score_le_cap hi (hd y hy).2 (hg y hy) (hl y hy) (hr y hy))
    rw [show h.dot (rowCap i p false)=_ from histogram_dot P d
      (fun y => rowCap i p false (d y)) (rowCap i p false) hd (fun _ _ => rfl)]
    apply le_trans _ lim
    simp only [rowScore,sum_add_distrib,←mul_sum]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hGrade) (Nat.mul_le_mul_left _ hLow)
  have force8 (hr : ∀ y∈P,rowOK (d y) (g y) (l y) false false=true) : False := by
    have s := score false hr 1 (by decide)
    change 110≤h.one*12+h.two*14+h.three*13+h.four*15+h.five*14 at s
    have lim := sum_le_sum (s:=P) (fun y hy => absent_pivot_score (hr y hy))
    have dot := histogram_dot P d (fun y => capFour (d y)) capFour hd (fun _ _ => rfl)
    rw [←dot,sum_add_distrib,←mul_sum] at lim
    change _ ≤ h.one*18+h.two*18+h.three*21+h.four*23+h.five*24 at lim
    omega
  have yes8 : hasTerminal h 8=true := by
    cases he : hasTerminal h 8 with
    | true => rfl
    | false => rw [he] at hRow; exact (force8 hRow).elim
  obtain ⟨_,h4,h5⟩ := terminal_eight_structure h sz (by decide : 8≤8) yes8
  rw [yes8] at hRow
  have s := score true hRow 1 (by decide)
  have b := score true hRow 0 (by decide)
  change 110≤h.one*13+h.two*14+h.three*13+h.four*15+h.five*14 at s
  change 25≤h.one*3+h.two*3+h.three*4+h.four*4+h.five*5 at b
  have deg (y : V) (hy : y∈P) : d y≤3 := by
    have h4' : d y≠4 := fun he => (show 0<h.four from card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,he⟩⟩).ne h4.symm
    have h5' : d y≠5 := fun he => (show 0<h.five from card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,he⟩⟩).ne h5.symm
    have := hd y hy
    omega
  have sub : (P.filter fun y => g y=9) ⊆ (P.filter fun y => d y=3) := by
    intro y hy
    obtain ⟨hy,eq⟩ := mem_filter.mp hy
    have r := hRow y hy
    have := deg y hy
    simp [rowOK,eq] at r
    exact mem_filter.mpr ⟨hy,by omega⟩
  refine ⟨?_,show 1≤h.three ∧ h.three≤2 by omega,show _≤16+h.three by omega,
    (card_le_card sub).trans (show h.three≤2 by omega),?_⟩
  · intro y hy
    have r := hRow y hy
    have := deg y hy
    simp only [rowOK,decide_eq_true_eq] at r
    exact ⟨(hd y hy).1,this,by omega⟩
  · by_contra hn
    apply force8
    intro y hy
    have r := hRow y hy
    have no : ¬(g y=8 ∧ ((d y=2 ∧ 7≤l y) ∨ (d y=1 ∧ l y=7))) := fun he => hn ⟨y,hy,he⟩
    simp only [rowOK,decide_eq_true_eq] at r ⊢
    exact ⟨r.1,r.2.1,by grind⟩

#print axioms equality_rows
end Erdos151.Order67.EightExterior
