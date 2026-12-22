import Order67ThirteenHighTenJointDegreeRefinement

/-! Finite score bounds for the three complementary column degrees at a nine-neighbour root. -/
namespace Erdos151.Order67.RankTenJoint

def nineColumnCeiling (d : Nat) : Nat :=
  if 5 ≤ d then 10 else if d = 2 then 8 else min 9 (7+d)

def nineLowBudget (C X h b : Nat) : Nat :=
  if h = 1 ∨ (h = 2 ∧ C < 20+b+X) then 8 else if h ≤ 3 then 9 else 10

def nineAdjustedLow (k h b : Nat) : Nat :=
  if (b = 9 ∧ h ≤ 3) ∨ b = k then b-h-1 else
    min (min 13 (b+nonbareRamseyCap (10-b))) (b+nonbareRamseyCap (k-b)) - h

def nineGradeScore (C X w h b : Nat) : Nat :=
  let k := nineLowBudget C X h b
  if b ≤ k ∧ b ≤ 7+h then w*(b-5)+nineAdjustedLow k h b else 0

def nineRowScore (C X w h : Nat) : Nat :=
  max (max (nineGradeScore C X w h 6) (nineGradeScore C X w h 7))
    (max (nineGradeScore C X w h 8) (nineGradeScore C X w h 9))

theorem nine_row_score_ge {C X w h b : Nat} (hb : 6 ≤ b) (ht : b ≤ 9) :
    nineGradeScore C X w h b ≤ nineRowScore C X w h := by
  unfold nineRowScore
  rcases (show b=6 ∨ b=7 ∨ b=8 ∨ b=9 by omega) with rfl|rfl|rfl|rfl <;> omega

def nineHistogramRejects (d f g n2 n3 n4 w : Nat) : Bool :=
  let C := nineColumnCeiling d + nineColumnCeiling f + nineColumnCeiling g
  let X := n3 + 2*n4
  let s := nineRowScore C X w
  decide ((9-n2-n3-n4)*s 1 + n2*s 2 + n3*s 3 + n4*s 4 <
    w*(21 + (d-2) + (f-2) + (g-2)) + 74)

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem bounded_histograms_checked :
    ∀ (d f g p : Fin 10) (u v : Fin 2),
      3 ≤ p.val → p.val+u.val+v.val ≤ 9 → u.val+v.val ≤ 1 →
      d.val+f.val+g.val = p.val+2*u.val+3*v.val →
      ([1,2,3] : List Nat).any (nineHistogramRejects d f g p u v) = true := by decide +kernel

theorem nine_histogram_weight {d f g n2 n3 n4 : Nat}
    (hd : d ≤ 9) (hf : f ≤ 9) (hg : g ≤ 9) (hn : 3 ≤ n2)
    (hN : n2+n3+n4 ≤ 9) (hBig : n3+n4 ≤ 1)
    (hCount : d+f+g = n2+2*n3+3*n4) : ∃ w, nineHistogramRejects d f g n2 n3 n4 w = true := by
  have h := bounded_histograms_checked ⟨d,by omega⟩ ⟨f,by omega⟩ ⟨g,by omega⟩
    ⟨n2,by omega⟩ ⟨n3,by omega⟩ ⟨n4,by omega⟩ hn hN hBig hCount
  obtain ⟨w,_,hw⟩ := List.any_eq_true.mp h
  exact ⟨w,hw⟩

#print axioms nine_row_score_ge
#print axioms nine_histogram_weight
end Erdos151.Order67.RankTenJoint
