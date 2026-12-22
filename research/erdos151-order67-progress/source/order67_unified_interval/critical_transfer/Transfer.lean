import Std

/-! Arithmetic and comparison lemmas. The graph and census inputs are explicit. -/
namespace Order67.CriticalTransfer

theorem restriction_good (u m : Nat) (good : Prop)
    (small : u < m) (extract : ¬ good → m ≤ u) : good := by
  apply Classical.byContradiction
  intro bad
  exact (Nat.not_le_of_gt small) (extract bad)

theorem transfer (H q u : Nat) (good : Prop)
    (size : H + q + u = 67) (high : 24 ≤ H) (core : 22 ≤ q)
    (extract : ¬ good → 22 ≤ u)
    (at22 : q = 22 → good → False)
    (at23 : q = 23 → good → False) : 24 ≤ q := by
  have hg := restriction_good u 22 good (by omega) extract
  have n22 : q ≠ 22 := fun h => at22 h hg
  have n23 : q ≠ 23 := fun h => at23 h hg
  omega

theorem enlarged_exterior (H q u t : Nat)
    (size : H + q + u = 67) (room : t + 44 ≤ H + q) : u + t < 24 := by
  omega

theorem thirteen_more (H u : Nat)
    (size : H + 24 + u = 67) (high : 33 ≤ H) : u + 13 < 24 := by
  omega

def Tri {V : Type} (R : V → V → Prop) (x y z : V) : Prop :=
  R x y ∧ R y z ∧ R z x

def Joined {V : Type} (B R : V → V → Prop) (x y : V) : Prop :=
  B x y ∨ R x y

/-- G is restricted ambient adjacency, B is bare, R is one colour. -/
theorem comparison {V : Type} (G B R : V → V → Prop)
    (sub : ∀ x y, Joined B R x y → G x y)
    (noBare : ∀ x y z, Tri G x y z → ¬ B x y)
    (both : ∀ x y z, Tri G x y z →
      (R x y ∨ R y z ∨ R z x) ∧ ¬ Tri R x y z) :
    (∀ x y z, ¬ Tri (Joined B R) x y z) ∧
    (∀ S : V → Prop, (∀ x y, S x → S y → ¬ Joined B R x y) →
      (∀ x y, S x → S y → ¬ B x y) ∧
      (∀ x y z, S x → S y → S z → ¬ Tri G x y z)) := by
  constructor
  · intro x y z ht
    obtain ⟨a,b,c⟩ := ht
    have e := sub x y a
    have f := sub y z b
    have g := sub z x c
    exact (both x y z ⟨e,f,g⟩).2
      ⟨Or.resolve_left a (noBare x y z ⟨e,f,g⟩),
       Or.resolve_left b (noBare y z x ⟨f,g,e⟩),
       Or.resolve_left c (noBare z x y ⟨g,e,f⟩)⟩
  · intro S h
    constructor
    · intro x y hx hy bare
      exact h x y hx hy (Or.inl bare)
    · intro x y z hx hy hz ht
      rcases (both x y z ht).1 with a | b | c
      · exact h x y hx hy (Or.inr a)
      · exact h y z hy hz (Or.inr b)
      · exact h z x hz hx (Or.inr c)

theorem private_arithmetic (w c P m j r p : Nat)
    (reached : c ≤ w) (hits : 2*c ≤ w+P+m)
    (sel : 2*m ≤ 5*j) (five : m ≤ 2*j+r) (index : c=p+j) :
    2*p ≤ w+P+r ∧ 10*p+m ≤ 5*(w+c) ∧
    15*p+m ≤ 5*(w+c+P) ∧ 5*(w+c) ≤ 10*w+m := by omega

theorem order22_budget (a b f : Nat) (size : a+b+f=22)
    (even : (b+2*f)%2=0)
    (bounds : 59*a+71*b+80*f ≤
      40*a+36*b+30*f+7*(5*a+4*b+3*f)+180) : b+2*f ≤ 22 := by omega

theorem order23_budget (a b f z E g J : Nat) (size : a+b+f=23)
    (even : (b+2*f)%2=0) (cut : E+z=5*a+4*b+3*f)
    (charge : 4*b ≤ J+z+4*g+5*a)
    (coverage : 4*(56*a+68*b+77*f+g+8*z+5*a)+J ≤
        4*(40*a+36*b+30*f+5*E+352+z)) :
    73*(b+2*f)+3*f+47*z ≤ 1891 ∧ b+2*f ≤ 24 := by omega

theorem order23_reversal (b twiceLinks : Nat) (count : b ≤ 18)
    (rank : 552+3*b ≤ twiceLinks) (prices : twiceLinks ≤ 276+18*b) :
    False := by omega

/-- Equations (1)–(3) of Strict.md, with natural subtraction avoided. -/
theorem strict_count (M b f s D Z J : Nat)
    (degrees : 192+b+2*f=2*M) (limit : M ≤ 108)
    (cycles : 120+5*s+Z ≤ M+D) (drops : D+s ≤ J+f)
    (single : s=0 → D=J) (interior : 2*J+D ≤ b+f+9*s+2*Z) : False := by
  by_cases h : s=0
  · have := single h
    omega
  · omega

#print axioms transfer
#print axioms restriction_good
#print axioms comparison
#print axioms private_arithmetic
#print axioms order22_budget
#print axioms order23_budget
#print axioms order23_reversal
#print axioms strict_count
end Order67.CriticalTransfer
