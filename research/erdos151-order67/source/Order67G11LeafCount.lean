import Order67G11LeafPaint

/-! Two directed credits for each discarded pair, and one credit for
a degree-two root whose star neighbour has already discarded their spoke. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring Residual Generalisation12.Luna G11 G12
open scoped Classical

variable {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph (Fin n)} {e : V ↪ Fin n}

namespace LeafPlan
variable {c : V → V → Bool} (P : LeafPlan G e c)

noncomputable def nearStar (G : SimpleGraph (Fin n)) (e : V ↪ Fin n) (x y : V) : Nat :=
  if x ∈ surviving G e ∧ (nonbareGraph G e).Adj x y ∧ e y ∈ stars G then 1 else 0

noncomputable def point (x y : V) : Nat := if P.points x y then 1 else 0

theorem point_sum : ∑ x, ∑ y, P.point x y = P.A.card := by
  have row (x : V) : ∑ y, P.point x y = if x ∈ P.A then 1 else 0 := by
    by_cases h : x ∈ P.A <;> simp [point,points,h]
  simp_rw [row]
  rw [← card_filter]
  simp

theorem nearStar_sum :
    (surviving G e).card ≤ (untouched G e).card + ∑ x, ∑ y, nearStar G e x y := by
  have d (x : V) (_ : x ∈ (univ : Finset V)) : (if x ∈ surviving G e then 1 else 0) ≤
      (if x ∈ untouched G e then 1 else 0) + ∑ y, nearStar G e x y := by
    by_cases a : x ∈ surviving G e
    · rw [if_pos a]
      by_cases b : x ∈ untouched G e
      · rw [if_pos b]; omega
      rw [if_neg b,zero_add]
      simp only [untouched,mem_filter,a,true_and] at b
      push Not at b
      obtain ⟨y,xy,sy⟩ := b
      simpa only [nearStar,if_pos (And.intro a (And.intro xy sy))] using
        (single_le_sum (f:=nearStar G e x) (fun _ _ => Nat.zero_le _) (mem_univ y))
    rw [if_neg a]; omega
  have u := sum_le_sum d
  rw [sum_add_distrib,← card_filter,← card_filter] at u
  simpa using u

theorem paid_pair (sym : ∀ x y, c x y = c y x) (x y : V) :
    bit (P.comparison true sym) x y + bit (P.comparison false sym) x y +
      bit (nonbareGraph G e) x y + spoke G (e x) (e y) + P.point x y + P.point y x +
      nearStar G e x y ≤
      2*bit (G.comap e) x y + 2*central G (e x) (e y) + central G (e y) (e x) := by
  have j (b : Bool) : (P.comparison b sym).Adj x y ↔
      ambientBare G (e x) (e y) ∨ (nonbareGraph G e).Adj x y ∧ P.dye b x y = b := Iff.rfl
  by_cases cut : P.dropPair x y
  · have facts : (nonbareGraph G e).Adj x y ∧ e x ∉ stars G ∧ e y ∉ stars G ∧
        P.point x y + P.point y x ≤ 1 := by
      rcases cut with a|a
      · obtain ⟨u,v,w,t⟩ := P.source a
        exact ⟨u,v,w,by simp [point,a,show ¬P.points y x from fun h => t h.1]⟩
      obtain ⟨u,v,w,t⟩ := P.source a
      exact ⟨u.symm,w,v,by simp [point,a,show ¬P.points x y from fun h => t h.1]⟩
    obtain ⟨m,hx,hy,le⟩ := facts
    have nb : ¬ ambientBare G (e x) (e y) := fun a => a.2 m.2
    have a : (G.comap e).Adj x y := m.1
    simp only [bit,j,dye,if_pos cut,nb,false_or,m,a,if_true,spoke,hx,nearStar,hy,
      and_false,false_and,if_false,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      Bool.true_eq_false]
    omega
  have eq (b : Bool) : bit (P.comparison b sym) x y = bit (painted G e c b sym) x y := by
    have h : (painted G e c b sym).Adj x y ↔
      ambientBare G (e x) (e y) ∨ (nonbareGraph G e).Adj x y ∧ paint G e c b x y = b := Iff.rfl
    simp only [bit,j,h,dye,if_neg cut]
  rw [eq true,eq false]
  have stop := not_or.mp cut
  simp only [point,if_neg stop.1,if_neg stop.2,add_zero]
  unfold nearStar
  split
  next h =>
    obtain ⟨leaf,m,hy⟩ := h
    have hl := (mem_filter.mp leaf).2.1
    have hx := leaves_not_stars hl
    have thin := leaf_not_thick hl m.1
    have nb : ¬ ambientBare G (e x) (e y) := fun a => a.2 m.2
    have a : (G.comap e).Adj x y := m.1
    have h' (b : Bool) : (painted G e c b sym).Adj x y ↔
      ambientBare G (e x) (e y) ∨ (nonbareGraph G e).Adj x y ∧ paint G e c b x y = b := Iff.rfl
    simp only [bit,h',paint,hy,thin,m,a,spoke,hx,nb,or_true,if_true,if_false,false_or,
      Bool.not_true,Bool.not_false,Bool.false_eq_true,Bool.true_eq_false,and_false,false_and]
    omega
  rw [add_zero]
  exact paint_pair G e c sym x y

#print axioms paid_pair
end LeafPlan
end Erdos151.Order67.G11Core
