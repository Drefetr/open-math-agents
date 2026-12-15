import Order67G11RootSums

/-! A child column may depend on the high vertices removed at the root.
All columns used in a single sum have the same marked-edge weight. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

def Priced (p : Nat → Nat → Table) (H D s j : Nat) : Prop :=
  ∀ b t, (p b t).j = j ∧
    ∃ E, H ≤ E+t+(if 6 ≤ b then 1 else 0) ∧ (p b t).Sound E D (s-1)

variable {n H D s j : Nat} (G : SimpleGraph (Fin n)) (X : ∀ v, SharedRoot G v s)
  {p : Nat → Nat → Table}

theorem selected_price (prices : Priced p H D s j) (h4 : G.CliqueFree 4)
    (hH : Erdos151.Order67.highCount G ≤ H) (hD : ∀ v, bareDegree G v ≤ D)
    (v : Fin n) :
    let T := p (bareDegree G v) (highBareContacts G v)
    T.supports (n-1-G.degree v+(X v).I.card) = true ∧
    T.price (n-1-G.degree v+(X v).I.card) ≤ scaledPotential 100 j
      (induceLabelled (labelOriginal G) (rootDeletionVertices G v (X v).I)) := by
  obtain ⟨hj,E,hE,prev⟩ := prices (bareDegree G v) (highBareContacts G v)
  let R := rootDeletionVertices G v (X v).I
  let L := labelOriginal G
  let J := induceLabelled L R
  have hh := (X v).budget
  change Generalisation12.Luna.highCount J + _ + _ ≤ _ at hh
  have hp := prev J ((G.cliqueFree_induce_iff _ _).mpr (fun t _ => h4 t))
    (fun T ht => by have := (X v).drop T ht; omega) (by omega)
    (fun x => (forbidden_degree_le_of_induce L R x).trans
      (by rw [show L = labelOriginal G from rfl,forbidden_degree_of_original]; exact hD _))
  rw [Fintype.card_coe,show R.card = n-1-G.degree v+(X v).I.card from (X v).order_eq,hj] at hp
  exact hp

theorem selected_deletion (hj : j ≤ 100) (prices : Priced p H D s j)
    (h4 : G.CliqueFree 4)
    (hH : Erdos151.Order67.highCount G ≤ H) (hD : ∀ v, bareDegree G v ≤ D) :
    0 ≤ ∑ v, deletionTerm n (G.degree v) (G.degree v - bareDegree G v) (X v).I.card
      (tailBound (G.degree v - bareDegree G v) (X v).I.card) (received (fun x => (X x).I) v)
      j ((p (bareDegree G v) (highBareContacts G v)).price (n-1-G.degree v+(X v).I.card)) := by
  have hd := sum_deletionTerm (labelOriginal G) j hj (fun v => (X v).I)
    (fun v => (X v).selected)
    (fun v => tailBound (G.degree v - bareDegree G v) (X v).I.card) (residual_le G X)
    (fun v => (p (bareDegree G v) (highBareContacts G v)).price (n-1-G.degree v+(X v).I.card))
    (fun v => (selected_price G X prices h4 hH hD v).2)
  rw [Fintype.card_fin] at hd
  refine hd.trans_eq (sum_congr rfl fun v _ => ?_)
  exact congrArg (fun z => deletionTerm n (G.degree v) z (X v).I.card
    (tailBound (G.degree v - bareDegree G v) (X v).I.card) (received (fun x => (X x).I) v)
    j ((p (bareDegree G v) (highBareContacts G v)).price (n-1-G.degree v+(X v).I.card)))
      (marked_degree_eq G v)

#print axioms selected_deletion
end Erdos151.Order67.G11
