import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1

/-! Project the subtarget eleven-anchor catalogue to score, residue order and edge count. -/
namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

open Finset SimpleGraph
open scoped Classical

/-- A graph of score at most 73 realizes one of the projected catalogue rows. -/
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
      ((∑ x ∈ univ \ I, min (contacts I x) 2), R.card, e) ∈ ([
        (71,6,7), (72,5,4), (72,5,5), (72,6,7), (72,6,8), (73,4,2),
        (73,4,3), (73,5,4), (73,5,5), (73,5,6), (73,5,7), (73,6,6),
        (73,6,7), (73,6,8), (73,6,9), (73,6,10)] : List (Nat × Nat × Nat))

/-- Graph exclusions at order four and at the indicated edge counts for orders five and six. -/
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
      let z := R.card
      ¬ (z = 4 ∨ (z = 5 ∧ (e = 4 ∨ e = 6 ∨ e = 7)) ∨
        (z = 6 ∧ (e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 10)))

/-- Filtering the projected numerical catalogue by the graph exclusions. -/
def H3 : Prop :=
  ([
        (71,6,7), (72,5,4), (72,5,5), (72,6,7), (72,6,8), (73,4,2),
        (73,4,3), (73,5,4), (73,5,5), (73,5,6), (73,5,7), (73,6,6),
        (73,6,7), (73,6,8), (73,6,9), (73,6,10)] : List (Nat × Nat × Nat)).all (fun (s,z,e) =>
    decide ((z = 4 ∨ (z = 5 ∧ (e = 4 ∨ e = 6 ∨ e = 7)) ∨
        (z = 6 ∧ (e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 10))) ∨ (72 ≤ s ∧ ((z = 5 ∧ e = 5) ∨ (z = 6 ∧ e = 9))))) = true

theorem main : H1 → H2 → H3 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro listed excluded certificate G hK4 hNo14
  dsimp only
  intro I hI hLocal hSize hLow
  have member := listed G hK4 hNo14 I hI hLocal hSize hLow
  have checked := List.all_eq_true.mp certificate _ member
  exact ((of_decide_eq_true checked).resolve_left
    (excluded G hK4 hNo14 I hI hLocal hSize hLow)).2

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
