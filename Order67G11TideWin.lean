import Order67G11TideSpec

/-! A state is won if it belongs to some closed family of lower bounds.
Their union lets different branches reuse independently proved boxes. -/
namespace Erdos151.Order67.G11Core.Tide

def Win (u : Nat) : Goal := fun i t e d v => ∃ B, Closed u B ∧ B i t e d v

private theorem rule_mono {u i t e d v : Nat} {B C : Goal}
    (le : ∀ i t e d v, B i t e d v → C i t e d v)
    (rule : Rule u t e d (admissible u i t e d v B)) :
    Rule u t e d (admissible u i t e d v C) := by
  have sub {q y r} (h : admissible u i t e d v B q y r) :
      admissible u i t e d v C q y r :=
    ⟨h.1, fun c e' d' hc ok he hd => le _ _ _ _ _ (h.2 c e' d' hc ok he hd)⟩
  rcases rule with ⟨a,b,m,h,z,test,strict⟩ | ⟨r,k,hr,hk,bound,next⟩ | ⟨r,k,hr,hk,bound,next⟩
  · exact Or.inl ⟨a,b,m,h,z,fun q y qy y5 bad =>
      test q y qy y5 (fun good => bad (sub good)),strict⟩
  · exact Or.inr (Or.inl ⟨r,k,hr,hk,bound,fun y y5 hy => sub (next y y5 hy)⟩)
  · exact Or.inr (Or.inr ⟨r,k,hr,hk,bound,fun q y qy y5 hy => sub (next q y qy y5 hy)⟩)

theorem win_closed (u : Nat) : Closed u (Win u) := by
  intro i t e d v ok h
  obtain ⟨B,closed,claim⟩ := h
  exact rule_mono (fun _ _ _ _ _ h => ⟨B,closed,h⟩) (closed i t e d v ok claim)

theorem win_of_rule {u i t e d v : Nat}
    (rule : Rule u t e d (admissible u i t e d v (Win u))) : Win u i t e d v := by
  let C : Goal := fun j s f a w =>
    Win u j s f a w ∨ (j = i ∧ s = t ∧ f = e ∧ a = d ∧ w = v)
  refine ⟨C,?_,Or.inr ⟨rfl,rfl,rfl,rfl,rfl⟩⟩
  intro j s f a w ok h
  apply rule_mono (B := Win u) (fun _ _ _ _ _ claim => Or.inl claim)
  rcases h with old | ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact win_closed u j s f a w ok old
  · exact rule

structure Cell where
  i : Nat
  t : Nat
  T : Nat
  l : Nat
  E : Nat
  U : Nat
  D : Nat
  v : Nat
  deriving Inhabited

def Paid (p : Cell) : Prop :=
  ∀ {u t e d v : Nat}, u ≤ p.U → p.t ≤ t → t ≤ p.T → p.l ≤ e → e ≤ p.E →
    d ≤ p.D → v ≤ p.v → Legal u p.i t e d → Win u p.i t e d v

theorem Paid.weaken {p p' : Cell} (h : Paid p) (hi : p.i = p'.i)
    (ht : p.t ≤ p'.t) (hT : p'.T ≤ p.T) (hl : p.l ≤ p'.l) (hE : p'.E ≤ p.E)
    (hU : p'.U ≤ p.U) (hD : p'.D ≤ p.D) (hv : p'.v ≤ p.v) : Paid p' := by
  intro u t e d v u' t' T' l' E' D' v' ok
  rw [← hi] at ok ⊢
  exact h (Nat.le_trans u' hU) (Nat.le_trans ht t') (Nat.le_trans T' hT)
    (Nat.le_trans hl l') (Nat.le_trans E' hE) (Nat.le_trans D' hD) (Nat.le_trans v' hv) ok

/-- Each triple gives the two inclusive endpoints of a loss interval and
a lower bound for the decrease of internal excess throughout it. -/
def ranges (q : Nat) : List (Nat × Nat × Nat) :=
  [(1,1,8+2*q), (2,2,14+2*q), (3,9,18+2*q), (10,10,14+2*q),
   (11,11,8+2*q), (12,20,8+q), (21,23,8)]

def child (p : Cell) (q y a b z : Nat) : Cell :=
  ⟨p.i+1,max 21 (p.t-b),p.T-a,8,p.E-z,p.U,p.D+5-2*y,p.v-(36-4*y+2*q)⟩

def Step (p : Cell) (q y r : Nat) : Prop :=
  p.v ≤ 36-4*y+2*q+4*triangle (p.i+1) ∧
  ∀ a b z, (a,b,z) ∈ ranges q → r+1 ≤ b → a+21 ≤ p.T → z+8 ≤ p.E →
    Paid (child p q y a b z)

set_option maxRecDepth 8192 in
private theorem ranges_checked :
    ((List.range 6).all fun q => (List.range 23).all fun j =>
      (ranges q).any fun s =>
        decide (s.1 ≤ j+1 ∧ j+1 ≤ s.2.1 ∧ s.2.2 ≤ drop (j+1) q)) = true := by
  decide +kernel

private theorem cover {q c : Nat} (hq : q ≤ 5) (lo : 1 ≤ c) (hi : c ≤ 23) :
    ∃ a b z, (a,b,z) ∈ ranges q ∧ a ≤ c ∧ c ≤ b ∧ z ≤ drop c q := by
  cases c with
  | zero => omega
  | succ j =>
    have row := List.all_eq_true.mp ranges_checked q (List.mem_range.mpr (by omega))
    have col := List.all_eq_true.mp row j (List.mem_range.mpr (by omega))
    obtain ⟨⟨a,b,z⟩,mem,le⟩ := List.any_eq_true.mp col
    exact ⟨a,b,z,mem,of_decide_eq_true le⟩

theorem Step.admissible {p : Cell} {u t e d v q y r : Nat} (s : Step p q y r)
    (qy : q ≤ y) (y5 : y ≤ 5) (hu : u ≤ p.U) (ht : p.t ≤ t) (hT : t ≤ p.T)
    (_hl : p.l ≤ e) (hE : e ≤ p.E) (hD : d ≤ p.D) (hv : v ≤ p.v)
    (ok : Legal u p.i t e d) : admissible u p.i t e d v (Win u) q y r := by
  refine ⟨Nat.le_trans hv s.1,?_⟩
  intro c e' d' loss next de dd
  have large := next.low
  have high := ok.high
  have minE := next.minimum
  obtain ⟨a,b,z,mem,ac,cb,zd⟩ := cover (Nat.le_trans qy y5) (c := c) (by omega) (by omega)
  have paid : Paid (child p q y a b z) := s.2 a b z mem (by omega) (by omega) (by omega)
  exact paid hu (by simp only [child]; omega) (by simp only [child]; omega) minE
    (by simp only [child]; omega) (by simp only [child]; omega)
    (by simp only [child]; omega) next

#print axioms win_closed
#print axioms win_of_rule
#print axioms Paid.weaken
#print axioms Step.admissible
end Erdos151.Order67.G11Core.Tide
