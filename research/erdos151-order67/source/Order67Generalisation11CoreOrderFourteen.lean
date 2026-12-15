import Order67Generalisation11SmallCoreColouring

/-! A four-clique-free edge-Ramsey core of minimum positive degree eight uses fourteen vertices. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring
open scoped Classical

noncomputable def active {n : Nat} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  univ.filter fun x => 0<G.degree x

theorem active_of_adj {n : Nat} {G : SimpleGraph (Fin n)} {a x : Fin n} (h : G.Adj a x) :
    x∈active G := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rw [←G.card_neighborFinset_eq_degree]
  exact card_pos.mpr ⟨a,(G.mem_neighborFinset _ _).mpr h.symm⟩

private theorem active_row_sum {n : Nat} (G : SimpleGraph (Fin n)) (a : Fin n) :
    (∑ x ∈ active G, if G.Adj a x then 1 else 0) = G.degree a := by
  classical
  have h : (active G).filter (G.Adj a) = G.neighborFinset a := by
    ext x
    simp only [mem_filter,G.mem_neighborFinset,and_iff_right_iff_imp]
    exact active_of_adj
  rw [←card_filter,h,G.card_neighborFinset_eq_degree]

theorem fourteen_active_of_uncolourable {n : Nat} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hR : ¬ ∃ co, GoodEdgeColoring G co) (h8 : ∀ v, 0<G.degree v → 8≤G.degree v) :
    14 ≤ (active G).card := by
  classical
  by_contra! small
  have ht : ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
    by_contra none
    apply hR
    refine ⟨fun _ _ => false,fun _ _ => rfl,?_⟩
    intro a b c hab hbc hca _
    exact none ⟨a,b,c,hab,hca.symm,hbc⟩
  obtain ⟨a,b,c,hab,hac,hbc⟩ := ht
  have hdeg (v : Fin n) (hm : v∈active G) := h8 v (mem_filter.mp hm).2
  have ha := hdeg a (active_of_adj hab.symm)
  have hb := hdeg b (active_of_adj hab)
  have hc := hdeg c (active_of_adj hac)
  let hit (v x : Fin n) : Nat := if G.Adj v x then 1 else 0
  let k (x : Fin n) := hit a x+hit b x+hit c x
  have forb (x : Fin n) (ax : G.Adj a x) (bx : G.Adj b x) : ¬G.Adj c x :=
    no_adj_on_common_pair hG hab hac hbc ax bx
  have total : (∑ x ∈ active G,k x)=G.degree a+G.degree b+G.degree c := by
    simp only [k,hit,sum_add_distrib,active_row_sum]
  let D := (active G).filter fun x => k x≤1
  have point (x : Fin n) : k x + (if k x≤1 then 1 else 0) ≤ 2 := by
    by_cases ax : G.Adj a x <;> by_cases bx : G.Adj b x <;> by_cases cx : G.Adj c x <;>
      first | exact False.elim (forb x ax bx cx) | simp [k,hit,ax,bx,cx]
  have bound := sum_le_sum (s:=active G) (fun x _ => point x)
  have hd : D.card ≤ 2 := by
    simp only [sum_add_distrib,total,←card_filter,sum_const,smul_eq_mul] at bound
    change ((active G).filter fun x => k x ≤ 1).card ≤ 2
    omega
  apply hR
  apply colourable_of_triangle_and_two_exceptions hG a b c hab hac hbc D hd
  intro x pos hx
  have hm : x∈active G := mem_filter.mpr ⟨mem_univ _,pos⟩
  have hk : ¬ k x≤1 := fun h => hx (mem_filter.mpr ⟨hm,h⟩)
  by_cases ax : G.Adj a x <;> by_cases bx : G.Adj b x <;> by_cases cx : G.Adj c x <;>
    simp_all [k,hit]

#print axioms active_of_adj
#print axioms fourteen_active_of_uncolourable
end Erdos151.Order67.G11Core