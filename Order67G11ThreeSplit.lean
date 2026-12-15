import Order67G11ThreeSwap

/-! There are 53 outsiders. A total charge below 190 permits at most
94 endpoints. The singleton assignments occur at distinct anchors, so
there are twelve or thirteen of them. In either case there are at
least 65 minus twice that number of assignments of size two. -/
namespace Erdos151.Order67.G11.Three
open Finset SimpleGraph G12
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {v : Fin 67} {ends : Fin 67 → Finset (Fin 67)}

structure Repairs (G : SimpleGraph (Fin 67)) (v : Fin 67)
    (ends : Fin 67 → Finset (Fin 67)) (A X : Finset (Fin 67)) (p : Fin 67 → Fin 67) : Prop where
  data : Assignment G v ends
  four : G.CliqueFree 4
  cap : ∀ U, Safe G U → U.card ≤ 13
  degree : G.degree v = 13
  inside : A ⊆ G.neighborFinset v
  large : 12 ≤ A.card
  priv : ∀ i ∈ A, p i ∈ coverOutsiders G v ∧ ends (p i) = {i}
  out : X ⊆ coverOutsiders G v
  two : ∀ x ∈ X, (ends x).card = 2

namespace Assignment
variable (F : Assignment G v ends)
    (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13) (d : G.degree v = 13)

include F h4 cap d

theorem of_small (cost : (∑ x ∈ coverOutsiders G v, (2*contactB G v x+contactU G v x)) ≤ 189) :
    ∃ A X p, 65 ≤ X.card + 2*A.card ∧ Repairs G v ends A X p := by
  let O := coverOutsiders G v
  let S := G.neighborFinset v
  let P := O.filter fun x => (ends x).card = 1
  let X := O.filter fun x => (ends x).card = 2
  have n : O.card = 53 := by unfold O; rw [coverOutsiders_card,d]
  have m : S.card = 13 := by unfold S; rw [card_neighborFinset_eq_degree,d]
  have single (x) (hx : x ∈ P) : ∃ i, ends x = {i} :=
    card_eq_one.mp (mem_filter.mp hx).2
  choose! f hf using single
  let A := P.image f
  have out : P ⊆ O := filter_subset _ _
  have inj : Set.InjOn f P := by
    intro x hx y hy eq
    exact F.single_unique h4 cap d (out hx) (out hy) (mem_filter.mp hx).2 (by rw [hf x hx,hf y hy,eq])
  have size : A.card = P.card := card_image_of_injOn inj
  have hit (i) (hi : i ∈ A) : ∃ x ∈ O, ends x = {i} := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact ⟨x,out hx,hf x hx⟩
  have sub : A ⊆ S := by
    intro i hi
    obtain ⟨x,hx,eq⟩ := hit i hi
    exact F.sub x hx (by simp [eq])
  choose! p hp using hit
  have bound := (sum_le_sum (s := O) (fun x hx => F.small x hx)).trans cost
  rw [← mul_sum] at bound
  have a := sum_le_sum (s := O) (fun x hx =>
    show 2 ≤ (ends x).card + (if (ends x).card = 1 then 1 else 0) by
      have := F.num x hx
      split <;> omega)
  have b := sum_le_sum (s := O) (fun x hx =>
    show 3 ≤ (ends x).card + 2*(if (ends x).card = 1 then 1 else 0) +
      (if (ends x).card = 2 then 1 else 0) by
      have := F.num x hx
      split_ifs <;> omega)
  rw [sum_const,smul_eq_mul,n,sum_add_distrib,← card_filter] at a
  rw [sum_const,smul_eq_mul,n,sum_add_distrib,sum_add_distrib,← mul_sum,← card_filter,← card_filter] at b
  change 53*2 ≤ (∑ x ∈ O, (ends x).card) + P.card at a
  change 53*3 ≤ (∑ x ∈ O, (ends x).card) + 2*P.card + X.card at b
  exact ⟨A,X,p,by omega,F,h4,cap,d,sub,by omega,hp,filter_subset _ _,fun _ h => (mem_filter.mp h).2⟩

#print axioms of_small
end Assignment
end Erdos151.Order67.G11.Three
