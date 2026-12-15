import Order67Generalisation12SharedRoot
import Order67G11SharpCheck

/-! The common neighbours of the two anchors give a further contribution
to the edge count in a saturated triangle-free link. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph Generalisation12.Luna LinkBounds
open scoped Classical

private theorem side_card {n : Nat} (G : SimpleGraph (Fin n)) (r a b : Fin n)
    (rb : G.Adj r b) :
    let O := univ \ ({r,a,b} : Finset (Fin n))
    O.card + 1 ≤ (O.filter fun x => ¬G.Adj b x).card + G.degree b := by
  intro O
  let X := O.filter fun x => ¬G.Adj b x
  have sub : insert r O ⊆ X ∪ G.neighborFinset b := by
    intro x hx
    by_cases ad : G.Adj b x
    · exact mem_union_right _ ((G.mem_neighborFinset _ _).mpr ad)
    · have ne : x ≠ r := fun he => ad (he.symm ▸ rb.symm)
      exact mem_union_left _ (mem_filter.mpr ⟨(mem_insert.mp hx).resolve_left ne,ad⟩)
  have t := (card_le_card sub).trans (card_union_le X (G.neighborFinset b))
  rw [card_insert_of_notMem (by simp [O]),G.card_neighborFinset_eq_degree] at t
  exact t

private theorem sharpened_two {n k : Nat} (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3)
    (h2 : DiameterTwo G) (r a b : Fin n) (ab : a ≠ b) (row : ∀ z, G.Adj r z ↔ z=a ∨ z=b)
    (ka : G.degree a ≤ k) (kb : G.degree b ≤ k) (hk : k+3 ≤ n) :
    2*n-5+(n-3-k)^2 ≤ G.edgeFinset.card := by
  let O := univ \ ({r,a,b} : Finset (Fin n))
  let X := O.filter (fun x => ¬G.Adj b x)
  let Y := O.filter (fun y => ¬G.Adj a y)
  let Z := O.filter (fun z => G.Adj a z ∧ G.Adj b z)
  have ra := (row a).mpr (Or.inl rfl)
  have rb := (row b).mpr (Or.inr rfl)
  have cover : O ⊆ X ∪ Y ∪ Z := by
    intro x hx
    by_cases bx : G.Adj b x
    · by_cases ax : G.Adj a x
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,ax,bx⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,ax⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,bx⟩))
  have c := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le X Y) _))
  have size : O.card+3=n := by
    have s := card_sdiff_add_card_eq_card (subset_univ ({r,a,b} : Finset (Fin n)))
    have t : ({r,a,b} : Finset (Fin n)).card=3 := by simp [ra.ne,rb.ne,ab]
    rw [t,card_univ,Fintype.card_fin] at s
    exact s
  have x : O.card+1 ≤ X.card + G.degree b := side_card G r a b rb
  have y : O.card+1 ≤ Y.card + G.degree a := by
    have s := side_card G r b a ra
    rw [show ({r,b,a} : Finset (Fin n))={r,a,b} by ext z; simp [or_comm]] at s
    exact s
  have edges : n-1+Z.card+X.card*Y.card ≤ G.edgeFinset.card :=
    degree_two_link_edge_floor G ht h2 r a b ab row
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 1 ≤ X.card by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1 ≤ Y.card by omega)
  have p := Nat.mul_le_mul (show n-3-k ≤ i by omega) (show n-3-k ≤ j by omega)
  rw [hi,hj] at edges
  simp only [add_mul,mul_add,one_mul,mul_one] at edges
  rw [pow_two]
  omega

theorem stronger_link_bound {n k : Nat} (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3)
    (h2 : DiameterTwo G) (cap : ∀ v, G.degree v ≤ k) (hk : k+3 ≤ n) :
    min ((3*n+1)/2) (2*n-5+(n-3-k)^2) ≤ G.edgeFinset.card := by
  by_cases mindeg : ∀ v, 3 ≤ G.degree v
  · have h := link_floor_of_minimum_degree G mindeg
    exact (min_le_left _ _).trans (by omega)
  push Not at mindeg
  obtain ⟨r,low⟩ := mindeg
  have reach := two_step_degree_bound G h2 cap r
  have two : G.degree r=2 := by
    by_contra ne
    have p := Nat.mul_le_mul_right k (show G.degree r ≤ 1 by omega)
    rw [one_mul] at p
    omega
  obtain ⟨a,b,ab,row⟩ := card_eq_two.mp ((G.card_neighborFinset_eq_degree r).trans two)
  have adj (z : Fin n) : G.Adj r z ↔ z=a ∨ z=b := by
    rw [←G.mem_neighborFinset,row,mem_insert,mem_singleton]
  exact (min_le_right _ _).trans (sharpened_two G ht h2 r a b ab adj (cap a) (cap b) hk)

variable {n s : Nat} {G : SimpleGraph (Fin n)} {v : Fin n} (X : SharedRoot G v s)

theorem retained_stronger_link_bound (hk : X.I.card+3 ≤ G.degree v - bareDegree G v) :
    let h := G.degree v - bareDegree G v
    min ((3*h+1)/2) (2*h-5+(h-3-X.I.card)^2) ≤ X.link.edgeFinset.card := by
  have h : G.degree v - bareDegree G v = markedDegree (labelOriginal G) v := by
    rw [marked_original_card,original_partition G v,Nat.add_sub_cancel_left]
  have k : X.I.card = X.A.card := by rw [X.image_eq,card_map]
  dsimp only
  rw [h,k] at hk ⊢
  rw [X.iso.card_edgeFinset_eq]
  exact stronger_link_bound X.F X.tri (diameter_two_of_maximal X.tri X.sat)
    (triangle_free_link_degrees X.F X.tri X.mx) hk

theorem small_link_floor :
    (G.degree v - bareDegree G v = 7 → X.I.card = 4 → 9 ≤ X.link.edgeFinset.card) ∧
    (G.degree v - bareDegree G v = 8 → X.I.card = 5 → 11 ≤ X.link.edgeFinset.card) ∧
    (G.degree v - bareDegree G v = 8 → X.I.card = 4 → 12 ≤ X.link.edgeFinset.card) := by
  refine ⟨?_,?_,?_⟩ <;> intro h k <;>
    have bound := retained_stronger_link_bound X (by omega) <;>
    dsimp only at bound <;> rw [h,k] at bound <;> exact bound

theorem sharp_low_le :
    sharpLow (G.degree v-bareDegree G v) X.I.card X.low ≤ X.link.edgeFinset.card := by
  obtain ⟨a,b,c⟩ := small_link_floor X
  simp only [sharpLow,Prod.mk.injEq]
  split
  · next h => exact max_le X.lower (c h.1 h.2)
  split
  · next h => exact max_le X.lower (b h.1 h.2)
  split
  · next h => exact max_le X.lower (a h.1 h.2)
  exact X.lower

#print axioms stronger_link_bound
#print axioms retained_stronger_link_bound
#print axioms small_link_floor
#print axioms sharp_low_le
end Erdos151.Order67.G11
