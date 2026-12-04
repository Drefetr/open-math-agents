import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-! The triangle-free sides of the rooted cut have no independent four. Their possible
adjacency matrices are classified once at orders four, seven and eight. Bits are
numbered by row times the order plus the column after a permutation of the vertices.
The other two children use only the orders their respective root degrees require. -/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1

open Finset SimpleGraph
open scoped Classical

/-- Every admissible root-side graph at the three nontrivial orders appears in the finite atlas. -/
def H1 : Prop :=
  ∀ n : Nat, n = 4 ∨ n = 7 ∨ n = 8 → ∀ G : SimpleGraph (Fin n),
    (∀ u v w, G.Adj u v → G.Adj v w → G.Adj w u → False) → Gᶜ.CliqueFree 4 →
    ∃ c ∈ (if n = 4 then [18432, 26752, 18450, 27012, 27030, 30856] else if n = 7 then [213598463197314, 222394556227714, 213598458889350, 124133888773254, 231260468301958, 124133886658698, 124064896160272, 196341618971672, 115096676868258] else [6387312113610731532, 6387312113610731790, 4050076101316714770] : List Nat), ∃ e : Equiv.Perm (Fin n),
      ∀ u v, G.Adj u v ↔ c.testBit (n * (e u).val + (e v).val) = true

/-- The order-eight side classification suffices when a root has at most three neighbors. -/
def H2 : Prop :=
  (∀ G : SimpleGraph (Fin 8),
    (∀ u v w, G.Adj u v → G.Adj v w → G.Adj w u → False) → Gᶜ.CliqueFree 4 →
    ∃ c ∈ ([6387312113610731532, 6387312113610731790, 4050076101316714770] : List Nat), ∃ e : Equiv.Perm (Fin 8),
      ∀ u v, G.Adj u v ↔ c.testBit (8 * (e u).val + (e v).val) = true) →
  ∀ (B : SimpleGraph (Fin 12)) [DecidableRel B.Adj],
    B.CliqueFree 4 → Bᶜ.CliqueFree 4 → B.edgeFinset.card = 26 →
    ∀ v : Fin 12, B.degree v ≤ 3 →
    (univ.filter fun x => ∃ y, B.Adj x y ∧ ¬ ∃ w, B.Adj w x ∧ B.Adj w y).card ≤ 5

/-- The order-four and order-seven side classifications suffice in the minimum-degree-four case. -/
def H3 : Prop :=
  (∀ n : Nat, n = 4 ∨ n = 7 → ∀ G : SimpleGraph (Fin n),
    (∀ u v w, G.Adj u v → G.Adj v w → G.Adj w u → False) → Gᶜ.CliqueFree 4 →
    ∃ c ∈ (if n = 4 then [18432, 26752, 18450, 27012, 27030, 30856] else [213598463197314, 222394556227714, 213598458889350, 124133888773254, 231260468301958, 124133886658698, 124064896160272, 196341618971672, 115096676868258] : List Nat), ∃ e : Equiv.Perm (Fin n),
      ∀ u v, G.Adj u v ↔ c.testBit (n * (e u).val + (e v).val) = true) →
  ∀ (B : SimpleGraph (Fin 12)) [DecidableRel B.Adj],
    B.CliqueFree 4 → Bᶜ.CliqueFree 4 → B.edgeFinset.card = 26 →
    ∀ v : Fin 12, B.degree v = 4 → (∀ x, 4 ≤ B.degree x) →
    (univ.filter fun x => ∃ y, B.Adj x y ∧ ¬ ∃ w, B.Adj w x ∧ B.Adj w y).card ≤ 5

theorem main : H1 → H2 → H3 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H2_R1.H4 := by
  intro atlas sparse dense B inst hG hInd hEdges
  dsimp only
  intro _bareDegree
  have hGc : Bᶜ.CliqueFree 4 := by
    intro T hT
    have hI : B.IsIndepSet (T : Set (Fin 12)) := by
      intro x hx y hy hxy
      exact ((B.compl_adj x y).mp (hT.1 hx hy hxy)).2
    have hTop := hInd T hI
    have hFour := hT.2
    omega
  by_cases hs : ∃ x, B.degree x ≤ 3
  · obtain ⟨x, hx⟩ := hs
    exact sparse (atlas 8 (Or.inr (Or.inr rfl))) B hG hGc hEdges x hx
  · have hm (x : Fin 12) : 4 ≤ B.degree x := by
      have hx : ¬ B.degree x ≤ 3 := fun hx => hs ⟨x, hx⟩
      omega
    have he : ∃ v, B.degree v = 4 := by
      by_contra! hn
      have hf (x : Fin 12) : 5 ≤ B.degree x := by have := hm x; have := hn x; omega
      have ht := sum_le_sum (s := (univ : Finset (Fin 12))) (fun x _ => hf x)
      simp only [sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at ht
      rw [B.sum_degrees_eq_twice_card_edges] at ht
      omega
    obtain ⟨v,hv⟩ := he
    apply dense _ B hG hGc hEdges v hv hm
    intro n hn
    rcases hn with rfl | rfl
    · exact atlas 4 (Or.inl rfl)
    · exact atlas 7 (Or.inr (Or.inl rfl))

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1
