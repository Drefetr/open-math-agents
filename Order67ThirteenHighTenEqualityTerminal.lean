import Order67ThirteenHighTenExteriorHistogramCheck

namespace Erdos151.Order67.EightExterior
set_option maxHeartbeats 1500000

theorem terminal_eight_structure (h : Histogram)
    (size : h.one+h.two+h.three+h.four+h.five=8)
    {g : Nat} (hg : 8≤g) (ht : hasTerminal h g=true) :
    g=8 ∧ h.four=0 ∧ h.five=0 := by
  simp only [hasTerminal,List.any_eq_true,List.mem_range] at ht
  obtain ⟨c,_,t,ht,m,_,j,_,hh⟩ := ht
  simp only [terminalAt,decide_eq_true_eq] at hh
  obtain ⟨mj,first,second,last⟩ := hh
  have hs := Nat.le_max_left (strongCharge h t) (h.dot (fun d => d-2)-c)
  have ho := Nat.le_max_right (strongCharge h t) (h.dot (fun d => d-2)-c)
  have sc : 20+g+strongCharge h t≤24+2*m+j := by omega
  have oc : 20+g+(h.dot (fun d => d-2)-c)≤24+2*m+j := by omega
  clear hs ho last
  change c+4*m+j+8≤h.one*1+h.two*2+h.three*3+h.four*4+h.five*5 at first
  change c+5*m+2*j+8≤h.one*1+h.two*2+h.three*3+h.four*4+h.five*5+t at second
  change 20+g+(h.one*0+h.two*0+h.three*1+h.four*2+h.five*3-c)≤24+2*m+j at oc
  have casesT : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
  rcases casesT with rfl|rfl|rfl|rfl <;> simp [strongCharge,Histogram.dot] at sc <;> omega

def capFour : Nat → Nat
  | 1 => 18
  | 2 => 18
  | 3 => 21
  | 4 => 23
  | _ => 24

theorem absent_pivot_score {d g l : Nat} (hr : rowOK d g l false false=true) :
    4*(g-5)+l≤capFour d := by
  simp only [rowOK,decide_eq_true_eq] at hr
  have dd : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
  rcases dd with rfl|rfl|rfl|rfl|rfl <;> simp [capFour] at * <;> (try omega)
  have gg : g=10 ∨ g≤9 := by omega
  rcases gg with rfl|gg <;> simp at * <;> omega

#print axioms terminal_eight_structure
#print axioms absent_pivot_score
end Erdos151.Order67.EightExterior
