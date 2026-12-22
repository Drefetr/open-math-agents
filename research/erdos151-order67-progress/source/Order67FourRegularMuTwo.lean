import Order67BarePacking
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# No four-regular `mu = 2` graph on eleven vertices

A graph in which every vertex has degree four, every edge lies in no triangle and
every nonadjacent pair has exactly two common neighbours cannot have eleven
vertices.  Pairing every nonadjacent pair with its two common neighbours gives a
fixed-point-free involution of the set of nonadjacent pairs, so their number is
even; but a four-regular graph on eleven vertices has `55 - 22 = 33` nonadjacent
pairs, an odd number.

This is the combinatorial content of the final exclusion in the grade-seven
argument at thirteen highs.
-/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- Two increasing pairs with the same two-element underlying set coincide. -/
private theorem sorted_pair_eq {x y b d : V} (hxy : x < y) (hbd : b < d)
    (h : ({x, y} : Finset V) = {b, d}) : x = b ∧ y = d := by
  have hx : x ∈ ({b, d} : Finset V) := by rw [← h]; simp
  have hy : y ∈ ({b, d} : Finset V) := by rw [← h]; simp
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl
  · rcases hy with rfl | rfl
    · exact absurd rfl (ne_of_lt hxy)
    · exact ⟨rfl, rfl⟩
  · rcases hy with rfl | rfl
    · exact absurd hxy (not_lt.mpr hbd.le)
    · exact absurd rfl (ne_of_lt hxy)

open Classical in
/-- There is no four-regular triangle-free graph on eleven vertices in which every
nonadjacent pair has exactly two common neighbours. -/
theorem not_four_regular_mu_two_of_card_eleven
    (hcard : Fintype.card V = 11)
    (hdeg : ∀ v, G.degree v = 4)
    (htri : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hmu : ∀ a c, a ≠ c → ¬ G.Adj a c →
      (Finset.univ.filter (fun x => G.Adj a x ∧ G.Adj c x)).card = 2) :
    False := by
  classical
  let P := {p : V × V // p.1 < p.2 ∧ ¬ G.Adj p.1 p.2}
  haveI : Fintype P := Fintype.ofFinite P
  -- Counting the increasing nonadjacent pairs.
  have hAdjFull : (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card = 44 := by
    have h1 : 2 * G.edgeFinset.card =
        (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card := by
      simpa using G.two_mul_card_edgeFinset
    have h2 := G.sum_degrees_eq_twice_card_edges
    have hsum : (∑ v, G.degree v) = 44 := by
      simp only [hdeg]
      rw [Finset.sum_const, Finset.card_univ, hcard]
      norm_num
    omega
  let BL := Finset.univ.filter (fun p : V × V => p.1 < p.2 ∧ G.Adj p.1 p.2)
  let BG := Finset.univ.filter (fun p : V × V => p.2 < p.1 ∧ G.Adj p.2 p.1)
  have hdisj : Disjoint BL BG := by
    apply Finset.disjoint_left.mpr
    intro p hpL hpG
    exact absurd (mem_filter.mp hpL).2.1 (not_lt.mpr (mem_filter.mp hpG).2.1.le)
  have hunion : BL ∪ BG = Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2) := by
    ext p
    simp only [BL, BG, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨hlt, hadj⟩ | ⟨hgt, hadj⟩)
      · exact hadj
      · exact hadj.symm
    · intro hadj
      have hne : p.1 ≠ p.2 := hadj.ne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hlt, hadj⟩
      · exact Or.inr ⟨hgt, hadj.symm⟩
  have hcardBL : BL.card = 22 := by
    have hsum44 : BL.card + BG.card = 44 := by
      rw [← card_union_of_disjoint hdisj, hunion, hAdjFull]
    have hswap : BL.card = BG.card := by
      apply Finset.card_equiv (Equiv.prodComm V V)
      intro p
      simp only [BL, BG, mem_filter, mem_univ, true_and, Equiv.prodComm_apply]
      exact Iff.rfl
    omega
  have hAdjLt : (Finset.univ.filter (fun p : V × V => p.1 < p.2 ∧ G.Adj p.1 p.2)).card = 22 := by
    have hEq : (Finset.univ.filter (fun p : V × V => p.1 < p.2 ∧ G.Adj p.1 p.2)) = BL := by
      ext p
      simp [BL]
    rw [hEq]
    exact hcardBL
  have hLt : (Finset.univ.filter (fun p : V × V => p.1 < p.2)).card = 55 := by
    have h := Finset.card_product_filter_lt (s := (Finset.univ : Finset V))
    rw [Finset.univ_product_univ] at h
    rw [h, Finset.card_univ, hcard]
    norm_num [Nat.choose_two_right]
  have hcardP : Fintype.card P = 33 := by
    have hsub : Fintype.card P =
        (Finset.univ.filter (fun p : V × V => p.1 < p.2 ∧ ¬ G.Adj p.1 p.2)).card := by
      simpa using Fintype.card_subtype
        (fun p : V × V => p.1 < p.2 ∧ ¬ G.Adj p.1 p.2)
    rw [hsub]
    have heq : (Finset.univ.filter (fun p : V × V => p.1 < p.2 ∧ ¬ G.Adj p.1 p.2)) =
        (Finset.univ.filter (fun p : V × V => p.1 < p.2)).filter (fun p => ¬ G.Adj p.1 p.2) := by
      ext p
      simp [and_assoc]
    rw [heq]
    have hsplit := card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun p : V × V => p.1 < p.2))
      (p := fun p => G.Adj p.1 p.2)
    have hBL' : ((Finset.univ.filter (fun p : V × V => p.1 < p.2)).filter
        (fun p => G.Adj p.1 p.2)).card = 22 := by
      have hEq : (Finset.univ.filter (fun p : V × V => p.1 < p.2)).filter
          (fun p => G.Adj p.1 p.2) =
          Finset.univ.filter (fun p : V × V => p.1 < p.2 ∧ G.Adj p.1 p.2) := by
        ext p
        simp [and_assoc]
      rw [hEq, hAdjLt]
    omega
  -- The fixed-point-free involution on increasing nonadjacent pairs.
  let r : P → P → Prop := fun p q =>
    G.Adj p.1.1 q.1.1 ∧ G.Adj p.1.1 q.1.2 ∧ G.Adj p.1.2 q.1.1 ∧ G.Adj p.1.2 q.1.2
  have hsymm : Std.Symm r :=
    ⟨fun p q h => ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩⟩
  have hirrefl : Std.Irrefl r := ⟨fun p h => G.irrefl h.1⟩
  have hunique : ∀ p : P, ∃! q : P, r p q := by
    intro p
    have hp1 : p.1.1 < p.1.2 := p.2.1
    have hpnadj : ¬ G.Adj p.1.1 p.1.2 := p.2.2
    have hpne : p.1.1 ≠ p.1.2 := hp1.ne
    let common := Finset.univ.filter (fun x => G.Adj p.1.1 x ∧ G.Adj p.1.2 x)
    have hcommonCard : common.card = 2 := hmu p.1.1 p.1.2 hpne hpnadj
    obtain ⟨b, d, hbd, hcommonEq⟩ := card_eq_two.mp hcommonCard
    have hbmem : b ∈ common := by rw [hcommonEq]; simp
    have hdmem : d ∈ common := by rw [hcommonEq]; simp
    have hb1 : G.Adj p.1.1 b := (mem_filter.mp hbmem).2.1
    have hb2 : G.Adj p.1.2 b := (mem_filter.mp hbmem).2.2
    have hd1 : G.Adj p.1.1 d := (mem_filter.mp hdmem).2.1
    have hd2 : G.Adj p.1.2 d := (mem_filter.mp hdmem).2.2
    have hbnadj : ¬ G.Adj b d := fun h => htri p.1.1 b d hb1 h hd1.symm
    have huniq (q q' : P) (hq : r p q) (hq' : r p q') : q' = q := by
      have hq1 : q.1.1 ∈ common := mem_filter.mpr ⟨mem_univ _, hq.1, hq.2.2.1⟩
      have hq2 : q.1.2 ∈ common := mem_filter.mpr ⟨mem_univ _, hq.2.1, hq.2.2.2⟩
      have hq1' : q'.1.1 ∈ common := mem_filter.mpr ⟨mem_univ _, hq'.1, hq'.2.2.1⟩
      have hq2' : q'.1.2 ∈ common := mem_filter.mpr ⟨mem_univ _, hq'.2.1, hq'.2.2.2⟩
      have hpair (s : P) (h1 : s.1.1 ∈ common) (h2 : s.1.2 ∈ common) :
          ({s.1.1, s.1.2} : Finset V) = common := by
        apply eq_of_subset_of_card_le
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact h1
          · exact h2
        · rw [hcommonCard]
          simp [s.2.1.ne]
      have hset : ({q'.1.1, q'.1.2} : Finset V) = {q.1.1, q.1.2} := by
        rw [hpair q' hq1' hq2', hpair q hq1 hq2]
      obtain ⟨hx, hy⟩ := sorted_pair_eq q'.2.1 q.2.1 hset
      exact Subtype.ext (Prod.ext hx hy)
    rcases lt_or_gt_of_ne hbd with hlt | hlt
    · refine ⟨⟨(b, d), ⟨hlt, hbnadj⟩⟩, ⟨hb1, hd1, hb2, hd2⟩, ?_⟩
      intro q' hq'
      exact huniq ⟨(b, d), ⟨hlt, hbnadj⟩⟩ q' ⟨hb1, hd1, hb2, hd2⟩ hq'
    · refine ⟨⟨(d, b), ⟨hlt, fun h => hbnadj h.symm⟩⟩, ⟨hd1, hb1, hd2, hb2⟩, ?_⟩
      intro q' hq'
      exact huniq ⟨(d, b), ⟨hlt, fun h => hbnadj h.symm⟩⟩ q' ⟨hd1, hb1, hd2, hb2⟩ hq'
  have heven : Even (Fintype.card P) :=
    even_card_of_unique_symmetric_partner r hsymm hirrefl hunique
  obtain ⟨k, hk⟩ := heven
  rw [hcardP] at hk
  omega

#print axioms Erdos151.Order67.not_four_regular_mu_two_of_card_eleven

end Erdos151.Order67
