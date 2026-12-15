import Order67G11ElevenRootShared
import Order67G11ElevenRootForce

/-! When a private group has size two, every two vertices not hitting it
must be adjacent. They form a clique of size at most three. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset SimpleGraph G12 ZeroCover Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {n : Nat} {G : SimpleGraph (Fin 67)} {x y : Fin 67} {e : Fin n ↪ Fin 67}

theorem View.one (H : View G x e) (hy : y ∈ S G x) (one : m G x y = 1) :
    n ≤ debit G x e y + 3 := by
  have sz : (P G x y).card = 2 := by
    unfold m r at one
    rw [H.d] at one
    omega
  let F := univ.filter fun i => hits G x y (e i) = 0
  have small : F.card ≤ 3 := by
    by_contra! many
    obtain ⟨T,sub,num⟩ := exists_subset_card_eq (show 4 ≤ F.card from many)
    have miss (i) (hi : i ∈ T) : ∀ p ∈ P G x y, ¬ G.Adj (e i) p := by
      intro p hp a
      have pos : 0 < hits G x y (e i) := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,a⟩⟩
      exact pos.ne' (mem_filter.mp (sub hi)).2
    apply H.h4 (T.map e)
    refine ⟨?_,by rwa [card_map]⟩
    intro a ha b hb ne
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    by_contra no
    exact no (pair_need H.cap H.pure H.d hy Subset.rfl sz (H.hz i) (H.hz j)
      ne (miss i hi) (miss j hj) (fun b => no b.1)).1
  have le : n ≤ F.card + debit G x e y := by
    unfold F debit
    rw [card_filter,← sum_add_distrib]
    simpa only [sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fin] using
      sum_le_sum (s:=univ) (f:=fun _ : Fin n => (1 : Nat))
        (g:=fun i => (if hits G x y (e i) = 0 then 1 else 0) + hits G x y (e i))
        (fun _ _ => by split <;> omega)
  omega

#print axioms View.one
end Erdos151.Order67.G11.PureAnchor.Eleven
