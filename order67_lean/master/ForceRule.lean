import Init

/-! The weighted deletion recurrence at order 67. An action consists
of prices on excess, slack and forced neighbours. Every score at most
the population mean must work, including at the end of a debt interval. -/
namespace Erdos151.Order67.Master

abbrev Move := Int × Int × Int

def designated (q : Int) : Int := if q = 0 then 8 else if q = 1 then 4 else 0

def actionCost (p : Move) (q l r : Int) : Int :=
  p.1 * q + p.2.1 * l + p.2.2 * (designated q - r)

def below (p : Move) (e d q l r : Int) : Prop :=
  let z := p.1 * e + p.2.1 * (d-e)
  27 * actionCost p q l r ≤ z ∨ 37 * actionCost p q l r ≤ z

instance (p : Move) (e d q l r : Int) : Decidable (below p e d q l r) := by
  unfold below
  infer_instance

abbrev CostTable := Int → Int → Int

def checkMove (F : CostTable) (p : Move) (e d L : Int) : Bool :=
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
    decide (below p e d q l (min 9 (8+q)) → 18 ≤ e-18-2*q →
      585 + pay + F (e-18-2*q) v ≤ L)

def bands30 (F : CostTable) (e lo : Int) : List (Int × Move) → Bool
  | [] => decide (190 < lo)
  | (hi,p)::rest =>
    decide (lo ≤ hi) && checkMove F p e hi (F e lo) && bands30 F e (hi+1) rest

def test30 (F : CostTable) (bands : Int → List (Int × Move)) (e : Int) : Bool :=
  ((List.range 191).all fun j =>
    let d : Int := j
    decide (F e (d-1) ≤ F e d ∧ F (e-2) d ≤ F e d)) &&
      bands30 F e e (bands e)

theorem bands30_sound {F : CostTable} {e d lo : Int} {rows : List (Int × Move)}
    (ok : bands30 F e lo rows = true) (lower : lo ≤ d) (upper : d ≤ 190) :
    ∃ a b r, lo ≤ a ∧ a ≤ d ∧ d ≤ b ∧ checkMove F r e b (F e a) = true := by
  induction rows generalizing lo with
  | nil => simp [bands30] at ok; omega
  | cons y rest ih =>
    obtain ⟨z,r⟩ := y
    simp only [bands30,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases h : d ≤ z
    · exact ⟨lo,z,r,Int.le_refl _,lower,h,ok.1.2⟩
    obtain ⟨a,b,s,l,p,q,v⟩ := ih ok.2 (by omega)
    exact ⟨a,b,s,by omega,p,q,v⟩

end Erdos151.Order67.Master
