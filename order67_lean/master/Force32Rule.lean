import order67_lean.master.ForceRule

/-! At most eight live vertices can be lost before a continuing
step at support at most 35. Four or more lost vertices then force
an excess drop of at least 22. -/
namespace Erdos151.Order67.Master

def checkMove32 (F : CostTable) (p : Move) (e d L : Int) : Bool :=
  decide (0 ≤ p.2.1 ∧ 0 ≤ p.2.2) &&
  (List.range 6).all fun a => (List.range (6-a)).all fun b =>
    let q : Int := a
    let l : Int := b
    let v := min 190 (d + 5 - 2*(q+l))
    let pay := 44*q + 102*l
    decide (below p e d q l (8+q) → 546 + pay ≤ L) &&
    decide (below p e d q l 0 → 18 ≤ e-8-2*q →
      585 + pay + F (e-8-2*q) v ≤ L) &&
    decide (below p e d q l 1 → 18 ≤ e-14-2*q →
      585 + pay + F (e-14-2*q) v ≤ L) &&
    decide (below p e d q l 2 → 18 ≤ e-18-2*q →
      585 + pay + F (e-18-2*q) v ≤ L) &&
    decide (below p e d q l 7 → 18 ≤ e-22-2*q →
      585 + pay + F (e-22-2*q) v ≤ L)

def bands32 (F : CostTable) (e lo : Int) : List (Int × Move) → Bool
  | [] => decide (190 < lo)
  | (hi,p)::rest =>
    decide (lo ≤ hi) && checkMove32 F p e hi (F e lo) && bands32 F e (hi+1) rest

def test32 (F : CostTable) (bands : Int → List (Int × Move)) (e : Int) : Bool :=
  ((List.range 191).all fun j =>
    let d : Int := j
    decide (F e (d-1) ≤ F e d ∧ F (e-2) d ≤ F e d)) &&
      bands32 F e e (bands e)

theorem bands32_sound {F : CostTable} {e d lo : Int} {rows : List (Int × Move)}
    (ok : bands32 F e lo rows = true) (lower : lo ≤ d) (upper : d ≤ 190) :
    ∃ a b r, lo ≤ a ∧ a ≤ d ∧ d ≤ b ∧ checkMove32 F r e b (F e a) = true := by
  induction rows generalizing lo with
  | nil => simp [bands32] at ok; omega
  | cons y rest ih =>
    obtain ⟨z,r⟩ := y
    simp only [bands32,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases h : d ≤ z
    · exact ⟨lo,z,r,Int.le_refl _,lower,h,ok.1.2⟩
    obtain ⟨a,b,s,l,p,q,v⟩ := ih ok.2 (by omega)
    exact ⟨a,b,s,by omega,p,q,v⟩

end Erdos151.Order67.Master
