import Order67Generalisation12SaturatedLinkFloor
import Order67Generalisation12DeletionLuna

/-! Both the link floor and the deleted-tail upper bound use the same maximum independent set. -/
namespace Erdos151.Order67.LinkBounds
open Finset SimpleGraph
open scoped Classical

theorem independent_tail {n δ : Nat} (G : SimpleGraph (Fin n)) (I : Finset (Fin n))
    (ind : G.IsIndepSet I) (mind : ∀ x, δ≤G.degree x) :
    (G.induce ((univ \ I : Finset (Fin n)) : Set (Fin n))).edgeFinset.card + I.card*δ ≤
      G.edgeFinset.card := by
  classical
  have bal := Generalisation12.Luna.edge_delete_balance G I
  have emp : (G.induce (I : Set (Fin n))).edgeFinset=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have h : G.Adj x.val y.val := mem_edgeFinset.mp he
      exact ind x.property y.property h.ne h
  rw [emp,card_empty,add_zero] at bal
  have h := sum_le_sum (s:=I) (f:=fun _ => δ) (g:=fun x => G.degree x) (fun x _ => mind x)
  rw [sum_const,smul_eq_mul] at h
  omega

theorem saturated_link_ledger {n : Nat} (G : SimpleGraph (Fin n)) (hn : 2≤n)
    (ht : G.CliqueFree 3) (hm : ∀ F : SimpleGraph (Fin n), G≤F → F.CliqueFree 3 → F≤G)
    (I : Finset (Fin n)) (ind : G.IsIndepSet I) (maxI : ∀ A : Finset (Fin n), G.IsIndepSet A → A.card≤I.card) :
    let k := I.card
    let δ := (n-1+(k-1))/k
    let m := G.edgeFinset.card
    let w := (G.induce ((univ \ I : Finset (Fin n)) : Set (Fin n))).edgeFinset.card
    1≤k ∧ k<n ∧ δ≤k ∧ w+k*δ ≤ m ∧
    max ((n*δ+1)/2) (max (k*δ) (min ((3*n+1)/2) (n-1+(n-2-k)^2))) ≤ m := by
  classical
  intro k δ m w
  let r : Fin n := ⟨0,by omega⟩
  have h2 := diameter_two_of_maximal ht hm
  have cap : ∀ x, G.degree x≤k := triangle_free_link_degrees G ht maxI
  have reach := two_step_degree_bound G h2 cap
  have pos : 0<k := by
    by_contra! h
    have u := reach r
    rw [show k=0 by omega,mul_zero] at u
    omega
  have mind (x : Fin n) : δ≤G.degree x := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.succ_mul]
    have := reach x
    omega
  have tail : w+k*δ ≤ m := independent_tail G I ind mind
  have twice : n*δ≤2*m := link_floor_of_minimum_degree G mind
  have strict : k<n := by
    by_contra! h
    have top : I=univ := eq_of_subset_of_card_le (subset_univ I) (by simpa [k] using h)
    have zero : G.neighborFinset r=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have rz := (G.mem_neighborFinset _ _).mp hz
      exact ind (show r∈I by simp [top]) (show z∈I by simp [top]) rz.ne rz
    have u := reach r
    rw [←G.card_neighborFinset_eq_degree,zero,card_empty,zero_mul] at u
    omega
  exact ⟨pos,strict,(mind r).trans (cap r),tail,max_le (by omega) (max_le (by omega)
    (nonlinear_saturated_link_floor G ht h2 hn cap))⟩

#print axioms independent_tail
#print axioms saturated_link_ledger
end Erdos151.Order67.LinkBounds
