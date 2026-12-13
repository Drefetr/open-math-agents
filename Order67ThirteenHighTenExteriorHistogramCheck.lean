import Init

/-! A finite arithmetic certificate for the eight high neighbours of a grade-ten pivot. -/
namespace Erdos151.Order67.EightExterior

structure Histogram where
  one : Nat
  two : Nat
  three : Nat
  four : Nat
  five : Nat
deriving DecidableEq

def Histogram.dot (h : Histogram) (f : Nat → Nat) : Nat :=
  h.one*f 1+h.two*f 2+h.three*f 3+h.four*f 4+h.five*f 5

def Histogram.total (h : Histogram) := h.dot id

def strongCharge (h : Histogram) (t : Nat) : Nat :=
  h.dot fun d => d-2-(if d+t≤5 then 1 else 0)

def terminalAt (h : Histogram) (g c t m j : Nat) : Bool :=
  decide (m+j≤3 ∧ c+4*m+j+8≤h.total ∧ c+5*m+2*j+8≤h.total+t ∧
    20+g+max (strongCharge h t) (h.dot (fun d => d-2)-c)≤24+2*m+j)

def hasTerminal (h : Histogram) (g : Nat) : Bool :=
  (List.range 9).any fun c => (List.range 4).any fun t =>
    (List.range 4).any fun m => (List.range 4).any fun j => terminalAt h g c t m j

theorem has_terminal_of_witness {h : Histogram} {g c t m j : Nat}
    (hc : c≤8) (ht : t≤3) (hm : m≤3) (hj : j≤3) (w : terminalAt h g c t m j=true) :
    hasTerminal h g=true := by
  simp only [hasTerminal,List.any_eq_true,List.mem_range]
  exact ⟨c,by omega,t,by omega,m,by omega,j,by omega,w⟩

def rowOK (d g l : Nat) (p8 p9 : Bool) : Bool :=
  decide (1≤d ∧ d≤5 ∧ 6≤g ∧ g≤10 ∧ g≤d+7 ∧ (d<5 → g≤9) ∧ l≤13 ∧
    g-d-1≤l ∧ l+d≤(if g=10 then 9 else if g=9 then 11 else 13) ∧
    2*(2*(g-5)+l)≤26+d ∧ (d≤3 → 2*(g-5)+l≤16-d) ∧
    (d=1 → 2*(g-5)+l≤(if g≤7 then 12 else 13)) ∧
    (g=9 → d≤3 → l=8-d) ∧ (d=2 → g=8 → 7≤l → p8=true) ∧
    (d=1 → g=8 → l=7 → p8=true) ∧ (d=2 → g=9 → p9=true))

def weight (idx : Nat) := if idx=0 then 1 else if idx=1 then 2 else 3
def lowWeight (idx : Nat) := if idx=0 then 0 else 1

def rowScore (idx g l : Nat) := weight idx*(g-5)+lowWeight idx*l

/-- The table is certified independently for every admissible row. -/
def rowCapData : Array Nat := #[0,3,3,4,4,5,0,3,4,4,4,5,0,3,3,4,4,5,0,3,4,4,4,5,0,12,14,13,15,14,0,12,14,13,15,14,0,13,14,13,15,14,0,13,14,13,15,14,0,15,16,17,19,19,0,15,18,17,19,19,0,16,17,17,19,19,0,16,18,17,19,19]

def rowCap (idx : Nat) (p8 p9 : Bool) (d : Nat) : Nat :=
  rowCapData[idx*24+p8.toNat*12+p9.toNat*6+d]?.getD 0

def capScan : Bool :=
  (List.range 3).all fun i => [false,true].all fun p => [false,true].all fun q =>
    (List.range 6).all fun d => (List.range 11).all fun g => (List.range 14).all fun l =>
      !rowOK d g l p q || decide (rowScore i g l ≤ rowCap i p q d)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cap_scan : capScan = true := by decide

theorem row_score_le_cap {i d g l : Nat} {p q : Bool} (hi : i<3) (hd : d≤5) (hg : g≤10)
    (hl : l≤13) (hrow : rowOK d g l p q=true) : rowScore i g l ≤ rowCap i p q d := by
  have cut {a : Nat} {f : Nat → Bool} {j : Nat} (h : (List.range a).all f=true) (hj : j<a) :
      f j=true := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  have a := @cut 3 _ i cap_scan hi
  have b := List.all_eq_true.mp a p (by cases p <;> decide)
  have c := List.all_eq_true.mp b q (by cases q <;> decide)
  have z := @cut 6 _ d c (by omega)
  have y := @cut 11 _ g z (by omega)
  have x := @cut 14 _ l y (by omega)
  simpa only [hrow,Bool.not_true,Bool.false_or,decide_eq_true_eq] using x

def Valid (h : Histogram) (idx : Nat) (p8 p9 : Bool) : Bool :=
  (p8 || !hasTerminal h 8) && (p9 || !hasTerminal h 9) &&
  decide (h.dot (rowCap idx p8 p9) < weight idx*26+lowWeight idx*60)

def Certified (h : Histogram) : Prop :=
  ∃ (i : Nat) (p q : Bool), i<3 ∧ Valid h i p q=true

#print axioms cap_scan
#print axioms row_score_le_cap
#print axioms has_terminal_of_witness
end Erdos151.Order67.EightExterior
