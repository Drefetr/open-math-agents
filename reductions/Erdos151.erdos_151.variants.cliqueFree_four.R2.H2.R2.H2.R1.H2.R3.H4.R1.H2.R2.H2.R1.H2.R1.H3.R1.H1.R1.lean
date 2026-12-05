import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1

/-! Reduce the eleven-anchor classification to two residual graph exclusions. -/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1

open Finset SimpleGraph
open scoped Classical

/-- Every subtarget graph has one of the two remaining (residue order, edge count) pairs. -/
def H1 : Prop :=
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
    ∀ I : Finset (Fin 67), G.IsIndepSet I → terminal I → I.card = 11 →
      (∑ x ∈ univ \ I, min (contacts I x) 2) ≤ 73 →
      let R := (univ \ I).filter (fun x => I.filter (bare x) = ∅)
      let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
      (R.card = 5 ∧ e = 5) ∨ (R.card = 6 ∧ e = 9)

/-- The five-vertex, five-edge residue has no subtarget realization. -/
def H2 : Prop :=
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
    ∀ I : Finset (Fin 67), G.IsIndepSet I → terminal I → I.card = 11 →
      (∑ x ∈ univ \ I, min (contacts I x) 2) ≤ 73 →
      let R := (univ \ I).filter (fun x => I.filter (bare x) = ∅)
      let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
      R.card = 5 → e = 5 → False

/-- The six-vertex, nine-edge residue has no subtarget realization. -/
def H3 : Prop :=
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
    ∀ I : Finset (Fin 67), G.IsIndepSet I → terminal I → I.card = 11 →
      (∑ x ∈ univ \ I, min (contacts I x) 2) ≤ 73 →
      let R := (univ \ I).filter (fun x => I.filter (bare x) = ∅)
      let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
      R.card = 6 → e = 9 → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1.H1 := by
  classical
  intro boundary five six G hK4 _ _ hNo14
  dsimp only
  intro I hI hLocal hSize hLow
  obtain ⟨hOrder, hEdges⟩ | ⟨hOrder, hEdges⟩ :=
    boundary G hK4 hNo14 I hI hLocal hSize hLow
  · exact False.elim (five G hK4 hNo14 I hI hLocal hSize hLow hOrder hEdges)
  · exact False.elim (six G hK4 hNo14 I hI hLocal hSize hLow hOrder hEdges)

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1
