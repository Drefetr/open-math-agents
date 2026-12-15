import Order67Generalisation12SharedRoot

/-! A residual bound from the two sides of a maximum independent cut.
The selected side has minimum degree δ. The other has maximum degree k,
and its degree sum counts the crossing edges and twice the residual edges. -/

namespace Erdos151.Order67.LinkBounds
open Finset SimpleGraph
open scoped Classical

variable {n : Nat} (F : SimpleGraph (Fin n)) (I : Finset (Fin n))

theorem saturated_tail_ledger (hn : n ≠ 1)
    (ht : F.CliqueFree 3) (sat : ∀ J, F ≤ J → J.CliqueFree 3 → J ≤ F)
    (ind : F.IsIndepSet I) (mx : ∀ J : Finset (Fin n), F.IsIndepSet J → J.card ≤ I.card) :
    let k := I.card
    let t := n-k
    let δ := (n-2)/k+1
    let w := (F.induce ((univ \ I : Finset (Fin n)) : Set (Fin n))).edgeFinset.card
    2*w + k*δ ≤ k*t := by
  intro k t δ w
  let B := univ \ I
  have bc : B.card = t := by rw [show B = univ \ I from rfl,card_sdiff_of_subset
    (subset_univ _),card_univ,Fintype.card_fin]
  have up : ∀ x, F.degree x ≤ k := triangle_free_link_degrees F ht mx
  have mind (x : Fin n) : δ ≤ F.degree x := by
    have := x.isLt
    have reach := two_step_degree_bound F (diameter_two_of_maximal ht sat) up x
    have pos : 0 < k := by
      by_contra! bad
      rw [show k = 0 by omega,mul_zero] at reach
      omega
    exact (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have cross := sum_le_sum (s := I) (f := fun _ => δ) (g := fun x => F.degree x)
    (fun x _ => mind x)
  rw [sum_const,smul_eq_mul] at cross
  change k*δ ≤ ∑ x ∈ I,F.degree x at cross
  have bal := Generalisation12.Luna.edge_delete_balance F I
  have emp : (F.induce (I : Set (Fin n))).edgeFinset = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have h : F.Adj x.val y.val := mem_edgeFinset.mp he
      exact ind x.property y.property h.ne h
  rw [emp,card_empty,add_zero] at bal
  change F.edgeFinset.card = w + ∑ x ∈ I,F.degree x at bal
  have total := sum_sdiff (subset_univ I) (f := fun x => F.degree x)
  rw [F.sum_degrees_eq_twice_card_edges] at total
  change (∑ x ∈ B,F.degree x) + _ = _ at total
  have upper := sum_le_sum (s := B) (f := fun x => F.degree x) (g := fun _ => k) (fun x _ => up x)
  rw [sum_const,smul_eq_mul,bc,mul_comm t k] at upper
  omega

#print axioms saturated_tail_ledger

end Erdos151.Order67.LinkBounds

namespace Erdos151.Order67.Generalisation12.Luna
open Finset SimpleGraph LinkBounds
open scoped Classical

/-- The improved tail ledger uses exactly the retained image and the
contact graph from the common physical witness, including pure roots. -/
theorem SharedRoot.strong_tail {n s : Nat} {G : SimpleGraph (Fin n)} {v : Fin n}
    (X : SharedRoot G v s) :
    let h := G.degree v - bareDegree G v
    let k := X.I.card
    let t := h-k
    let δ := (h-2)/k+1
    2*X.w + k*δ ≤ k*t := by
  have part := original_partition G v
  have degree := marked_original_card G v
  have hdeg : G.degree v - bareDegree G v = markedDegree (labelOriginal G) v := by omega
  have hcard : X.I.card = X.A.card := by rw [X.image_eq,card_map]
  have ne : markedDegree (labelOriginal G) v ≠ 1 := by
    rw [degree]
    exact marked_original_ne_one G v
  dsimp only
  rw [hdeg,hcard,X.tail_eq]
  exact saturated_tail_ledger X.F X.A ne X.tri X.sat X.ind X.mx

#print axioms SharedRoot.strong_tail
end Erdos151.Order67.Generalisation12.Luna
