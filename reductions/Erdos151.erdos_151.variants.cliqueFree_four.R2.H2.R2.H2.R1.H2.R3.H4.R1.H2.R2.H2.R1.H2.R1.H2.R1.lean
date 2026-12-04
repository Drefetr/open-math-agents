import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1

/-! A packing shortfall at ten local independent anchors is ruled out by the middle-order
edge counts and the internally bare edges in the twelve-vertex tight residue. -/
namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

/-- The order-67 packing argument with its two finite residue inputs explicit. -/
def H1 : Prop :=
  (
    ∀ (n : ℕ), 12 ≤ n → n ≤ 15 → ∀ (B : SimpleGraph (Fin n)) [DecidableRel B.Adj],
    B.CliqueFree 4 → Bᶜ.CliqueFree 4 →
    (if n = 12 then 26 else if n = 13 then 33 else if n = 14 then 39 else 47) ≤ B.edgeFinset.card) →
  (∀ (B : SimpleGraph (Fin 12)) [DecidableRel B.Adj], B.CliqueFree 4 →
    (∀ T : Finset (Fin 12), B.IsIndepSet T → T.card ≤ 3) → B.edgeFinset.card = 26 →
    let edge (u v : Fin 12) := B.Adj u v ∧ ¬ ∃ w, B.Adj w u ∧ B.Adj w v
    (univ.filter fun x => ∃ y, edge x y).card ≤ 5) →
  ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
    (¬ ∃ S : Finset (Fin 67), 14 ≤ S.card ∧
      ∀ K, G.IsBigMaximalClique K → ¬ K ⊆ S) →
    let bare (x y : Fin 67) := G.Adj x y ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w y
    let contacts (K : Finset (Fin 67)) (x : Fin 67) := (K.filter (bare x)).card
    let privateAt (K : Finset (Fin 67)) (a x : Fin 67) :=
      x ∉ K ∧ G.Adj x a ∧ ∀ y ∈ K, y ≠ a → ¬ G.Adj x y
    let terminal (K : Finset (Fin 67)) :=
      (∀ x ∉ K, ∃ a ∈ K, G.Adj x a) ∧
      ∀ a ∈ K, ∀ x y, privateAt K a x → privateAt K a y → x ≠ y → G.Adj x y
    ∀ I : Finset (Fin 67), G.IsIndepSet I → terminal I → I.card = 10 →
      63 ≤ ∑ x ∈ univ \ I, min (contacts I x) 2

/-- Edge floors for the four middle Ramsey residues. -/
def H2 : Prop :=
  ∀ (n : ℕ), 12 ≤ n → n ≤ 15 → ∀ (B : SimpleGraph (Fin n)) [DecidableRel B.Adj],
    B.CliqueFree 4 → Bᶜ.CliqueFree 4 →
    (if n = 12 then 26 else if n = 13 then 33 else if n = 14 then 39 else 47) ≤ B.edgeFinset.card

/-- The internally bare edges of a tight residue have maximum degree at most two. -/
def H3 : Prop :=
  ∀ (B : SimpleGraph (Fin 12)) [DecidableRel B.Adj], B.CliqueFree 4 →
    (∀ T : Finset (Fin 12), B.IsIndepSet T → T.card ≤ 3) → B.edgeFinset.card = 26 →
    let edge (u v : Fin 12) := B.Adj u v ∧ ¬ ∃ w, B.Adj w u ∧ B.Adj w v
    ∀ x, (univ.filter (edge x)).card ≤ 2

/-- Given that degree bound, at most five vertices of the tight residue meet an internally bare edge. -/
def H4 : Prop :=
  ∀ (B : SimpleGraph (Fin 12)) [DecidableRel B.Adj], B.CliqueFree 4 →
    (∀ T : Finset (Fin 12), B.IsIndepSet T → T.card ≤ 3) → B.edgeFinset.card = 26 →
    let edge (u v : Fin 12) := B.Adj u v ∧ ¬ ∃ w, B.Adj w u ∧ B.Adj w v
    (∀ x, (univ.filter (edge x)).card ≤ 2) →
    (univ.filter fun x => ∃ y, edge x y).card ≤ 5

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro packing density maxDegree endpoints
  apply packing density
  intro B inst hClique hInd hEdges
  exact endpoints B hClique hInd hEdges (maxDegree B hClique hInd hEdges)

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H2_R1
