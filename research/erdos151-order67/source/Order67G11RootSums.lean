import Order67G11CoreTail
import Order67G11Deletion
import Order67G11Table
import Order67Generalisation12RawPhysical

/-! The same independent set in each saturated link supplies the inherited
child, the incidence count and the residual bound in the deletion sum. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph Generalisation12.Luna G12
open scoped Classical

variable {n s H D : Nat} {p : Table}
  (G : SimpleGraph (Fin n)) (X : ∀ v, SharedRoot G v s)

theorem degree_sub_bare (v : Fin n) : G.degree v - bareDegree G v = (markedNbrs G v).card :=
  by rw [original_partition G v,Nat.add_sub_cancel_left]

theorem marked_degree_eq (v : Fin n) : markedDegree (labelOriginal G) v = G.degree v - bareDegree G v :=
  (marked_original_card G v).trans (degree_sub_bare G v).symm

theorem retention_le (v : Fin n) : (X v).I.card ≤ G.degree v - bareDegree G v := by
  rw [(X v).image_eq,card_map,← marked_degree_eq G v]
  simpa only [Fintype.card_fin] using card_le_univ (X v).A

theorem count_le (v : Fin n) : received (fun x => (X x).I) v ≤ G.degree v - bareDegree G v :=
  (received_le (labelOriginal G) (fun x => (X x).I) (fun x => (X x).selected) v).trans_eq
    (marked_degree_eq G v)

theorem residual_le (v : Fin n) :
    (G.induce ((G.neighborFinset v \ (X v).I : Finset _) : Set _)).edgeFinset.card ≤
      tailBound (G.degree v - bareDegree G v) (X v).I.card := by
  refine (X v).residual.trans ?_
  have bound := (X v).strong_tail
  dsimp only [tailBound] at bound ⊢
  omega

theorem child_price (prev : p.Sound H D (s-1))
    (h4 : G.CliqueFree 4)
    (hH : Erdos151.Order67.highCount G ≤ H) (hD : ∀ v, bareDegree G v ≤ D)
    (v : Fin n) :
    p.supports (n-1-G.degree v+(X v).I.card) = true ∧
    p.price (n-1-G.degree v+(X v).I.card) ≤ scaledPotential 100 p.j
      (induceLabelled (labelOriginal G) (rootDeletionVertices G v (X v).I)) := by
  let R := rootDeletionVertices G v (X v).I
  let L := labelOriginal G
  let J := induceLabelled L R
  have hh := (X v).budget
  change Generalisation12.Luna.highCount J + _ + _ ≤ _ at hh
  have hp := prev J ((G.cliqueFree_induce_iff _ _).mpr (fun t _ => h4 t))
    (fun T ht => by have := (X v).drop T ht; omega) (by omega)
    (fun x => (forbidden_degree_le_of_induce L R x).trans
      (by rw [show L = labelOriginal G from rfl,forbidden_degree_of_original]; exact hD _))
  rw [Fintype.card_coe,show R.card = n-1-G.degree v+(X v).I.card from (X v).order_eq] at hp
  exact hp

theorem degree_identity (j : Nat) :
    (∑ v, (100*(G.degree v : Int) - j*Int.ofNat (G.degree v - bareDegree G v))) =
    2 * scaledPotential 100 j (labelOriginal G) := by
  have he (v : Fin n) : G.degree v - bareDegree G v = markedDegree (labelOriginal G) v := by
    rw [marked_original_card]
    have := original_partition G v
    omega
  simp only [he,Int.ofNat_eq_natCast]
  exact sum_deficit (labelOriginal G) j


theorem physical_deletion (hu : p.j ≤ 100) (prev : p.Sound H D (s-1))
    (h4 : G.CliqueFree 4)
    (hH : Erdos151.Order67.highCount G ≤ H) (hD : ∀ v, bareDegree G v ≤ D) :
    0 ≤ ∑ v, deletionTerm n (G.degree v) (G.degree v - bareDegree G v) (X v).I.card
      (tailBound (G.degree v - bareDegree G v) (X v).I.card) (received (fun x => (X x).I) v)
      p.j (p.price (n-1-G.degree v+(X v).I.card)) := by
  have hd := sum_deletionTerm (labelOriginal G) p.j hu (fun v => (X v).I)
    (fun v => (X v).selected)
    (fun v => tailBound (G.degree v - bareDegree G v) (X v).I.card) (residual_le G X)
    (fun v => p.price (n-1-G.degree v+(X v).I.card))
    (fun v => (child_price G X prev h4 hH hD v).2)
  rw [Fintype.card_fin] at hd
  refine hd.trans_eq (sum_congr rfl fun v _ => ?_)
  exact congrArg (fun z => deletionTerm n (G.degree v) z (X v).I.card
    (tailBound (G.degree v - bareDegree G v) (X v).I.card) (received (fun x => (X x).I) v)
    p.j (p.price (n-1-G.degree v+(X v).I.card))) (marked_degree_eq G v)

#print axioms degree_sub_bare
#print axioms marked_degree_eq
#print axioms retention_le
#print axioms count_le
#print axioms residual_le
#print axioms child_price
#print axioms degree_identity
#print axioms physical_deletion
end Erdos151.Order67.G11
