import Order67Generalisation12ClipLedger
import Order67Generalisation12ContactObjects
import Order67Generalisation12PairRemoval

namespace Erdos151.Order67.G12
open Finset SimpleGraph
open scoped BigOperators Classical

/-- For the all-root raw count, a two-bare-edge path is in particular
a forbidden contact into the root neighbourhood. -/
theorem twice_bare_paths_le_raw_all {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v x : Fin n) :
    2 * (((G.neighborFinset v).filter (fun y => Bare G v y ∧ Bare G x y)).card) ≤
      2 * contactB G v x + contactU G v x := by
  classical
  have h : (((G.neighborFinset v).filter (fun y => Bare G v y ∧ Bare G x y)).card) ≤
      contactB G v x := by
    unfold contactB
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hyn, _, hxy⟩ := Finset.mem_filter.mp hy
    have hvy : G.Adj v y := by simpa only [mem_neighborFinset] using hyn
    exact Finset.mem_filter.mpr ⟨by simpa only [mem_neighborFinset] using hvy, hxy⟩
  omega

/-- Ordered outsider pairs with root in R. Instantiate with univ or the high set. -/
noncomputable def clipPairs {n : ℕ} (G : SimpleGraph (Fin n))
    (R : Finset (Fin n)) : Finset (Fin n × Fin n) := by
  classical
  exact (R ×ˢ univ).filter fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2

noncomputable def clipAffected {n : ℕ} (G : SimpleGraph (Fin n))
    (R H : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (clipPairs G R).filter fun p => p.1 ∈ H ∧ p.2 ∈ H

noncomputable def clipDeduct {n : ℕ} (G : SimpleGraph (Fin n))
    (R H : Finset (Fin n)) (p : Fin n × Fin n) : ℕ := by
  classical
  exact if p ∈ clipAffected G R H then
    ((G.neighborFinset p.1).filter (fun y => Bare G p.1 y ∧ Bare G p.2 y)).card
  else 0

/-- The affected pairs are the same in the all-root and high-root sums. -/
theorem clip_affected_eq {n : ℕ} (G : SimpleGraph (Fin n)) (R H : Finset (Fin n))
    (hHR : H ⊆ R) : clipAffected G R H = clipAffected G H H := by
  classical
  ext p
  simp only [clipAffected, clipPairs, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true]
  constructor
  · rintro ⟨⟨_, hn⟩, hh⟩
    exact ⟨⟨hh.1, hn⟩, hh⟩
  · rintro ⟨⟨_, hn⟩, hh⟩
    exact ⟨⟨hHR hh.1, hn⟩, hh⟩

/-- The actual graph contact objects satisfy the shared finite clipping lemma.
The raw sum can now be transported differently for each choice of R. -/
theorem clip_actual_pairs {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (R H : Finset (Fin n)) :
    (∑ p ∈ clipPairs G R, contactLambda2 G p.1 p.2) +
        2 * (∑ p ∈ clipPairs G R, clipDeduct G R H p) ≤
      (∑ p ∈ clipPairs G R, (2 * contactB G p.1 p.2 + contactU G p.1 p.2)) +
        4 * (clipAffected G R H).card := by
  classical
  apply clip_sum_two_units (clipPairs G R) (clipAffected G R H)
    (fun p => contactLambda2 G p.1 p.2)
    (fun p => 2 * contactB G p.1 p.2 + contactU G p.1 p.2) (clipDeduct G R H)
  · exact Finset.filter_subset _ _
  · intro p _
    exact contactLambda2_le p.1 p.2
  · intro p _
    exact contactLambda2_le_four p.1 p.2
  · intro p _
    by_cases hp : p ∈ clipAffected G R H
    · simpa only [clipDeduct, dif_pos hp, if_pos hp] using
        @twice_bare_paths_le_raw_all n G (fun a b => Classical.propDecidable (G.Adj a b)) p.1 p.2
    · simp [clipDeduct, hp]
  · intro p _ hp
    simp [clipDeduct, hp]

/-- A marked root-neighbour has two neighbours outside the outsider pool:
the root and a triangle witness. -/
theorem marked_neighbour_outsider_cap {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {v y : Fin n} (hvy : G.Adj v y) (hmark : ¬ Bare G v y) :
    ((G.neighborFinset y).filter (fun x => x ≠ v ∧ ¬ G.Adj v x)).card + 2 ≤
      G.degree y := by
  classical
  have hw : ∃ z, G.Adj v z ∧ G.Adj y z := by
    by_contra hz
    apply hmark
    refine ⟨hvy, ?_⟩
    rintro ⟨z, hzv, hzy⟩
    exact hz ⟨z, hzv.symm, hzy.symm⟩
  obtain ⟨z, hvz, hyz⟩ := hw
  let L := (G.neighborFinset y).filter (fun x => x ≠ v ∧ ¬ G.Adj v x)
  have hvL : v ∉ L := by simp [L]
  have hzL : z ∉ L := by simp [L, hvz]
  have hzI : z ∉ insert v L := by
    intro hz
    rcases Finset.mem_insert.mp hz with h | h
    · exact hvz.ne.symm h
    · exact hzL h
  have hsub : insert z (insert v L) ⊆ G.neighborFinset y := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact (G.mem_neighborFinset _ _).mpr hyz
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact (G.mem_neighborFinset _ _).mpr hvy.symm
    · exact (Finset.mem_filter.mp hx).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hzI, Finset.card_insert_of_notMem hvL,
    G.card_neighborFinset_eq_degree] at hcard
  change L.card + 2 ≤ G.degree y
  omega

/-- An outsider incidence cannot contribute twice via both a bare edge
and the marked contact term U. -/
theorem contactU_incidence_not_bare {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {v x y : Fin n}
    (h : ∃ z ∈ commonNeighbours G v x, G.Adj y z) : ¬ Bare G x y := by
  rintro hb
  obtain ⟨z, hz, hyz⟩ := h
  simp only [commonNeighbours, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  exact hb.2 ⟨z, hz.2.symm, hyz.symm⟩

/-- Exact ordered bare-path count, for either choice of root set.
The two endpoints are nonadjacent automatically once they share a bare centre. -/
theorem clip_deduct_sum_eq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (R H : Finset (Fin n)) (hHR : H ⊆ R) :
    (∑ p ∈ clipPairs G R, clipDeduct G R H p) =
      ∑ y : Fin n,
        ((H.filter fun v => Bare G v y).card *
          ((H.filter fun v => Bare G v y).card - 1)) := by
  classical
  let good (p : Fin n × Fin n) (y : Fin n) : Prop :=
    (p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ≠ p.2) ∧ Bare G p.1 y ∧ Bare G p.2 y
  have hcell (p : Fin n × Fin n) (y : Fin n) :
      (p ∈ clipAffected G R H ∧ Bare G p.1 y ∧ Bare G p.2 y) ↔ good p y := by
    simp only [clipAffected, clipPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true, good]
    constructor
    · rintro ⟨⟨⟨_, hne, _⟩, h1, h2⟩, hby, hcy⟩
      exact ⟨⟨h1, h2, hne⟩, hby, hcy⟩
    · rintro ⟨⟨h1, h2, hne⟩, hby, hcy⟩
      have hna : ¬ G.Adj p.1 p.2 := by
        intro had
        exact hby.2 ⟨p.2, had.symm, hcy.1⟩
      exact ⟨⟨⟨hHR h1, hne, hna⟩, h1, h2⟩, hby, hcy⟩
  have hrow (p : Fin n × Fin n) :
      (if p ∈ clipPairs G R then clipDeduct G R H p else 0) =
        ∑ y : Fin n, if good p y then 1 else 0 := by
    rw [← Finset.card_filter]
    by_cases hp : p ∈ clipAffected G R H
    · have hs : p ∈ clipPairs G R := (Finset.mem_filter.mp hp).1
      rw [if_pos hs]
      simp only [clipDeduct, if_pos hp]
      congr 1
      ext y
      simp only [Finset.mem_filter, mem_univ, true_and, mem_neighborFinset,
        ← hcell, hp, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩
    · have hz : (univ.filter fun y => good p y) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact hp ((hcell p y).mpr (Finset.mem_filter.mp hy).2).1
      simp [clipDeduct, hp, hz]
  have hcol (y : Fin n) :
      (∑ p : Fin n × Fin n, if good p y then (1 : ℕ) else 0) =
        (H.filter fun v => Bare G v y).card *
          ((H.filter fun v => Bare G v y).card - 1) := by
    rw [← Finset.card_filter]
    have he : (univ.filter fun p => good p y) =
        (H.filter fun v => Bare G v y).offDiag := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag, good]
      tauto
    rw [he, Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  calc
    _ = ∑ p : Fin n × Fin n, if p ∈ clipPairs G R then clipDeduct G R H p else 0 := by
      rw [← Finset.sum_filter]
      simp
    _ = ∑ p : Fin n × Fin n, ∑ y : Fin n, if good p y then 1 else 0 :=
      Finset.sum_congr rfl fun p _ => hrow p
    _ = ∑ y : Fin n, ∑ p : Fin n × Fin n, if good p y then 1 else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun y _ => hcol y

/-- Identify our affected pair set with the repo's original graph pair ledger. -/
theorem clip_affected_high_eq {n : ℕ} (G : SimpleGraph (Fin n))
    (R : Finset (Fin n)) (hHR : highSet G ⊆ R) :
    clipAffected G R (highSet G) = nonadjHighPairs G := by
  classical
  rw [clip_affected_eq G R (highSet G) hHR]
  ext p
  simp only [clipAffected, clipPairs, nonadjHighPairs, highPairs,
    Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag,
    Finset.mem_univ, and_true]
  tauto

/-- Specialise the correction to the actual high set. Use R=univ for C and
R=highSet G for D. Only the independent raw budget estimate remains. -/
theorem clip_actual_high_budget {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (R : Finset (Fin n)) (hHR : highSet G ⊆ R) :
    let H := highSet G
    let T := ∑ y : Fin n,
      (H.filter (fun v => Bare G v y)).card * ((H.filter (fun v => Bare G v y)).card - 1)
    let A := (bareHighPairs G).card
    (∑ p ∈ clipPairs G R, contactLambda2 G p.1 p.2) + 2 * (T + 2 * A) ≤
      (∑ p ∈ clipPairs G R, (2 * contactB G p.1 p.2 + contactU G p.1 p.2)) +
        4 * (H.card * (H.card - 1)) := by
  classical
  intro H T A
  have hclip := clip_actual_pairs G R H
  rw [clip_deduct_sum_eq G R H hHR, clip_affected_high_eq G R hHR] at hclip
  have hpair := card_nonadjHighPairs_le (G := G)
  rw [← card_bareHighPairs (G := G)] at hpair
  have hA := Finset.card_le_card (bareHighPairs_subset (G := G))
  have hmul : (highSet G).card * ((highSet G).card - 1) =
      (highSet G).card * (highSet G).card - (highSet G).card := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [card_highPairs (G := G), ← hmul] at hA
  rw [← hmul] at hpair
  change A ≤ H.card * (H.card - 1) at hA
  change (nonadjHighPairs G).card ≤ H.card * (H.card - 1) - A at hpair
  change (∑ p ∈ clipPairs G R, contactLambda2 G p.1 p.2) + 2 * T ≤
    (∑ p ∈ clipPairs G R, (2 * contactB G p.1 p.2 + contactU G p.1 p.2)) +
    4 * (nonadjHighPairs G).card at hclip
  omega

#print axioms twice_bare_paths_le_raw_all
#print axioms clip_affected_eq
#print axioms clip_actual_pairs
#print axioms marked_neighbour_outsider_cap
#print axioms clip_deduct_sum_eq
#print axioms clip_actual_high_budget
#print axioms contactU_incidence_not_bare
end Erdos151.Order67.G12
