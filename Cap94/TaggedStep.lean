import Cap94.TaggedSum

/-!
# Induction on closed neighbourhoods

The floors and induction hypotheses enter independently. Blending
their inequalities at each child uses only a nonnegative coefficient
on the floor. No sign conditions on degrees or internal prices are
needed at intermediate levels.
-/

namespace Erdos151.GeneralLower.PaidDeletion.Tagged

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical
noncomputable section

variable {n C m : ℕ} {P S T : Finset (Fin n)} {F : SimpleGraph (Fin n)} {x : Fin n}


variable {f : Seed} {l b : Layer}

def Holds (l : Layer) (F : SimpleGraph (Fin n)) (P S : Finset (Fin n)) :=
  let u := l.rate
  2*((l.get P.card).z + u.b*S.card) ≤
    u.p*mass F P + 2*u.c*cutMass F S P + 2*u.t*mass F S

def Lower (f : Seed) (C : ℕ) (F : SimpleGraph (Fin n)) (P : Finset (Fin n)) :=
  2*f C P.card ≤ mass F P

theorem child_blend (check : test f C P.card l b = true) (x : Fin n)
    (h : Holds b F (child F P x) (child F S x))
    (g : Lower f (C-1) F (child F P x)) :
    let o := l.get P.card
    2 * (piece f C o b F P x + b.rate.b * (child F S x).card) ≤
      o.r*mass F (child F P x) +
      2*b.rate.c*cutMass F (child F S x) (child F P x) +
      2*b.rate.t*mass F (child F S x) := by
  have hle := (of_decide_eq_true (Bool.and_eq_true_iff.mp check).1).2.2.2.1
  have t := mul_le_mul_of_nonneg_left g (sub_nonneg.mpr hle)
  dsimp only [piece,blended,Holds,Lower] at h t ⊢
  linarith only [h,t]

theorem product_self (F : SimpleGraph (Fin n)) (P S : Finset (Fin n)) :
    product F P P S = square F P S := rfl

theorem mass_sum (tf : F.CliqueFree 3) (P S : Finset (Fin n)) :
    (∑ x ∈ P, mass F (child F S x)) =
      (P.card : ℤ)*mass F S - 2*product F P S S := by
  have h := cut_children tf P S S
  change (∑ x ∈ P, mass F (child F S x)) =
    (P.card : ℤ)*mass F S - product F P S S - product F P S S at h
  omega

theorem cut_sum (tf : F.CliqueFree 3) (P S : Finset (Fin n)) :
    (∑ x ∈ P, cutMass F (child F S x) (child F P x)) =
      (P.card : ℤ)*cutMass F S P - square F P S - product F P S P :=
  cut_children tf P S P

set_option maxHeartbeats 1000000 in
theorem holds_step (check : test f C P.card l b = true)
    (tf : F.CliqueFree 3) (bound : Bounded F P C) (inc : S ⊆ P)
    (base : Lower f C F P)
    (sub : ∀ x ∈ P, Holds b F (child F P x) (child F S x) ∧
      Lower f (C-1) F (child F P x)) :
    Holds l F P S := by
  have h := aggregate_bound check tf bound inc
  have w := (of_decide_eq_true (Bool.and_eq_true_iff.mp check).1).2.2.2.2
  have parent := mul_le_mul_of_nonneg_left base w
  have kids := sum_le_sum (s := P) fun x hx =>
    child_blend check x (sub x hx).1 (sub x hx).2
  simp only [← mul_sum,sum_add_distrib,tags_children F inc,cut_sum tf,
    mass_sum tf,product_self] at kids
  dsimp only [Holds,Lower,aggregate] at h parent ⊢
  linarith only [parent,h,kids]

/-- The dummy next layer has zero coefficients and no rows. -/
theorem holds_zero (F : SimpleGraph (Fin n)) (P S : Finset (Fin n)) : Holds zero F P S := by
  simp [Holds,Layer.get,zero]

def FloorAt (n : ℕ) (f : Seed) (C m : ℕ) : Prop :=
  ∀ (F : SimpleGraph (Fin n)) (P : Finset (Fin n)),
    P.card = m → F.CliqueFree 3 → Bounded F P C → Lower f C F P

def Level (n : ℕ) (f : Seed) (l : Layer) (C m : ℕ) : Prop :=
  ∀ (F : SimpleGraph (Fin n)) (P S : Finset (Fin n)), P.card = m →
    F.CliqueFree 3 → Bounded F P C → S ⊆ P → Holds l F P S ∧ Lower f C F P

theorem level_step (here : FloorAt n f C m) (check : test f C m l b = true)
    (tail : ∀ d, d ≤ C → Level n f b (C-1) (m-d-1)) :
    Level n f l C m := by
  intro F P S size tf cap sub
  subst m
  have base := here F P rfl tf cap
  refine ⟨holds_step check tf cap sub base ?_,base⟩
  intro x hx
  exact tail _ (degree_bound tf cap x) F _ _ (by have := child_size F hx; omega)
    tf (child_cap cap hx) (child_sub F sub x)

theorem three_levels {v : Certificate} (ok : valid f m v = true)
    (a : FloorAt n f 15 m)
    (b : ∀ i, i ≤ 15 → FloorAt n f 14 (m-i-1))
    (c : ∀ i, i ≤ 29 → FloorAt n f 13 (m-i-2))
    (d : ∀ i, i ≤ 42 → FloorAt n f 12 (m-i-3)) :
    Level n f v.root 15 m := by
  simp only [valid,Bool.and_eq_true] at ok
  obtain ⟨⟨r,u⟩,z⟩ := ok
  apply level_step a r
  intro i hi
  apply level_step (b i hi) (List.all_eq_true.mp u i (List.mem_range.mpr (by omega)))
  intro j hj
  have ij : i+j ≤ 29 := by omega
  rw [show m-i-1-j-1 = m-(i+j)-2 by omega]
  apply level_step (c (i+j) ij) (List.all_eq_true.mp z (i+j) (List.mem_range.mpr (by omega)))
  intro k hk F P S size tf cap _
  exact ⟨holds_zero F P S,d (i+j+k) (by omega) F P (by omega) tf cap⟩

end
end Erdos151.GeneralLower.PaidDeletion.Tagged
