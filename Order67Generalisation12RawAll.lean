import Order67Generalisation12ClipContactBridge
import Order67Generalisation12ContactCount
import Order67Generalisation12ContactFiber
import Order67Generalisation12DistanceTwo

namespace Erdos151.Order67.G12
open Finset SimpleGraph
open scoped BigOperators Classical

theorem clip_pairs_sum_eq_nested {n : Nat} (G : SimpleGraph (Fin n))
    (R : Finset (Fin n)) (f : Fin n × Fin n → Nat) :
    ∑ p ∈ clipPairs G R, f p =
      ∑ v ∈ R, ∑ x ∈ outsiderSet G v, f (v,x) := by
  classical
  rw [clipPairs, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro v _
  rw [outsiderSet, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  simp only [ne_comm]

theorem cover_outsiders_eq_outsiderSet {n : Nat} (G : SimpleGraph (Fin n))
    (v : Fin n) : coverOutsiders G v = outsiderSet G v := by
  classical
  ext x
  simp [coverOutsiders, outsiderSet, mem_neighborFinset]

theorem contactB_eq_bareContacts {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v x : Fin n) :
    contactB G v x = bareContacts G (G.neighborFinset v) x := by
  classical
  unfold contactB bareContacts
  congr 1
  ext y
  simp only [Finset.mem_filter, mem_neighborFinset]

theorem marked_link_dist_two_cap {n : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (y : Fin n)
    (F : SimpleGraph {v // v ∈ markedNbrs G y}) [DecidableRel F.Adj]
    (hT : F.CliqueFree 3)
    (hExt : ∀ a b, G.Adj a.val b.val → F.Adj a b) :
    (distTwoOrdered G y).card ≤ 2 * Fᶜ.edgeFinset.card := by
  classical
  let S := distTwoOrdered G y
  let W := {v // v ∈ markedNbrs G y}
  have hmem (p : Fin n × Fin n) (hp : p ∈ S) :
      p.1 ∈ markedNbrs G y ∧ p.2 ∈ markedNbrs G y := by
    simp only [S, distTwoOrdered, Finset.mem_filter, mem_univ, true_and] at hp
    simp only [markedNbrs, Finset.mem_filter, mem_univ, true_and]
    exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.1⟩⟩
  let f (p : {p // p ∈ S}) : W × W :=
    (⟨p.val.1, (hmem p.val p.property).1⟩, ⟨p.val.2, (hmem p.val p.property).2⟩)
  have hInj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun p : W × W => p.1.val) hab
    · exact congrArg (fun p : W × W => p.2.val) hab
  have hm (p : {p // p ∈ S}) : f p ∈ distTwoPairs F := by
    have hp := p.property
    simp only [S, distTwoOrdered, Finset.mem_filter, mem_univ, true_and] at hp
    obtain ⟨_,_,_,_,hne,_,z,hyz,hnz,haz,hbz⟩ := hp
    let zz : W := ⟨z, by simp [markedNbrs, hyz, hnz]⟩
    have haz' : F.Adj (f p).1 zz := hExt _ _ haz
    have hbz' : F.Adj (f p).2 zz := hExt _ _ hbz
    have hne' : (f p).1 ≠ (f p).2 := fun e => hne (congrArg Subtype.val e)
    have hna : ¬ F.Adj (f p).1 (f p).2 := by
      intro hab
      exact hT _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, haz', hbz'⟩)
    simp only [distTwoPairs, Finset.mem_filter, mem_univ, true_and]
    exact ⟨hne', hna, zz, haz', hbz'⟩
  have hsub : S.attach.image f ⊆ distTwoPairs F := by
    intro q hq
    obtain ⟨p,_, rfl⟩ := Finset.mem_image.mp hq
    exact hm p
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hInj, Finset.card_attach] at hle
  exact hle.trans (card_distTwoPairs_le F)

open Classical in
theorem raw_all_le {n : Nat} (G : SimpleGraph (Fin n))
    (F : (y : Fin n) → SimpleGraph {v // v ∈ markedNbrs G y})
    (hT : ∀ y, (F y).CliqueFree 3)
    (hExt : ∀ y a b, G.Adj a.val b.val → (F y).Adj a b) :
    (∑ p ∈ clipPairs G univ, (2 * contactB G p.1 p.2 + contactU G p.1 p.2)) ≤
      2 * (∑ y : Fin n, ((G.degree y - 1) * bareDegree G y +
        ((markedNbrs G y).card.choose 2 - (F y).edgeFinset.card))) := by
  classical
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, clip_pairs_sum_eq_nested, clip_pairs_sum_eq_nested]
  have hb := sum_bareContacts_neighborFinset_eq (G := G)
  simp_rw [cover_outsiders_eq_outsiderSet, ← contactB_eq_bareContacts] at hb
  rw [hb, contactU_incidence]
  have hu := Finset.sum_le_sum (s := (univ : Finset (Fin n)))
    (fun y _ => marked_link_dist_two_cap y (F y) (hT y) (hExt y))
  have hc (y : Fin n) :
      (F y)ᶜ.edgeFinset.card = (markedNbrs G y).card.choose 2 - (F y).edgeFinset.card := by
    have hh := card_edgeFinset_add_card_compl_edgeFinset (F y)
    rw [Fintype.card_coe] at hh
    omega
  simp_rw [hc] at hu
  rw [← Finset.mul_sum] at hu
  rw [Finset.sum_add_distrib]
  rw [Nat.mul_add]
  exact Nat.add_le_add_left hu _

#print axioms clip_pairs_sum_eq_nested
#print axioms marked_link_dist_two_cap
#print axioms raw_all_le
end Erdos151.Order67.G12
