import Order67OrdinaryMissedSetTransfer

/-! Recursion and parity for ordinary non-neighbour residuals with two simultaneous caps. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

def ResidualOrderCap (a s b : Nat) : Prop :=
  ∀ {n : Nat} (G : SimpleGraph (Fin n)), G.CliqueFree 4 → G.indepNum≤a →
    (∀ T, Safe G T → T.card ≤ s) → n≤b

theorem residual_order_cap_of_first_exclusion {a s b : Nat}
    (hx : ∀ F : SimpleGraph (Fin (b+1)), F.CliqueFree 4 → F.indepNum≤a →
      (∀ T, Safe F T → T.card ≤ s) → False) : ResidualOrderCap a s b := by
  intro n G hG ha hs
  have hi : G.IsIndepSet (↑(∅ : Finset (Fin n)) : Set (Fin n)) := by simp
  have hd : Disjoint (∅ : Finset (Fin n)) univ := by simp
  simpa using ordinary_missed_set_of_residual_exclusion hG ha hs hi hd (by simp)
    (by simpa using hx)

theorem residual_order_degree_interval {a s b n : Nat} {G : SimpleGraph (Fin n)}
    (prev : ResidualOrderCap a s b) (hG : G.CliqueFree 4) (ha : G.indepNum≤a+1)
    (hs : ∀ T, Safe G T → T.card ≤ s+1) (v : Fin n) :
    n ≤ G.degree v + b + 1 ∧ G.degree v ≤ s+1 := by
  let D := Gᶜ.neighborFinset v
  have hi : G.IsIndepSet (↑({v} : Finset (Fin n)) : Set (Fin n)) := by simp
  have hd : Disjoint ({v} : Finset (Fin n)) D := by
    apply Finset.disjoint_left.mpr
    intro z hz hm
    obtain rfl := mem_singleton.mp hz
    exact Gᶜ.irrefl ((Gᶜ.mem_neighborFinset _ _).mp hm)
  have hcross : ∀ x ∈ ({v} : Finset (Fin n)), ∀ z ∈ D, ¬G.Adj x z := by
    intro x hx z hz
    obtain rfl := mem_singleton.mp hx
    exact ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset _ _).mp hz)).2
  have hBound : D.card≤b := ordinary_missed_set_of_residual_exclusion hG ha hs hi hd hcross (by
    intro F hf hA hS
    simp only [card_singleton,Nat.add_sub_cancel] at hA hS
    have h := prev F hf hA hS
    omega)
  have hN := hs _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  rw [G.card_neighborFinset_eq_degree] at hN
  change (Gᶜ.neighborFinset v).card≤b at hBound
  rw [Gᶜ.card_neighborFinset_eq_degree,G.degree_compl,Fintype.card_fin] at hBound
  exact ⟨by omega,hN⟩

theorem residual_order_cap_step {a s b : Nat} (prev : ResidualOrderCap a s b) :
    ResidualOrderCap (a+1) (s+1) (b+s+2) := by
  intro n G hG ha hs
  by_cases hp : 0<n
  · obtain ⟨hl,hu⟩ := residual_order_degree_interval prev hG ha hs ⟨0,hp⟩
    omega
  · omega

theorem residual_order_cap_odd_step {a s b : Nat} (prev : ResidualOrderCap a s b)
    (hOdd : ((b+s+2)*(s+1))%2=1) : ResidualOrderCap (a+1) (s+1) (b+s+1) := by
  intro n G hG ha hs
  have hu := residual_order_cap_step prev G hG ha hs
  by_contra! hbig
  have he : n=b+s+2 := by omega
  have hreg (v : Fin n) : G.degree v=s+1 := by
    obtain ⟨h1,h2⟩ := residual_order_degree_interval prev hG ha hs v
    omega
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [hreg,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  have hprod : (b+s+2)*(s+1) = n*(s+1) := congrArg (fun x => x*(s+1)) he.symm
  omega

#print axioms residual_order_cap_of_first_exclusion
#print axioms residual_order_degree_interval
#print axioms residual_order_cap_step
#print axioms residual_order_cap_odd_step
end Erdos151.Order67
