import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1

/-! Separate five-vertex residues with nine saturated private groups and a size-two group. -/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

/-- Nine saturated private groups and a size-two group leave at most four residue vertices. -/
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
      let p (a : Fin 67) := ((univ \ I).filter (fun x => I.filter (bare x) = {a})).card
      let profile := (I.filter (fun a => p a = 3)).card = 9 ∧ ∃ b ∈ I, p b = 2
      profile → R.card ≤ 4

/-- Exclude a five-vertex, five-edge residue among the other private-group profiles. -/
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
      let p (a : Fin 67) := ((univ \ I).filter (fun x => I.filter (bare x) = {a})).card
      let profile := (I.filter (fun a => p a = 3)).card = 9 ∧ ∃ b ∈ I, p b = 2
      R.card = 5 → e = 5 → ¬ profile → False

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  classical
  intro small remaining G hG hNo
  dsimp only
  intro I hI hLocal hSize hCut hFive hEdges
  let bare (x y : Fin 67) := G.Adj x y ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w y
  let p (a : Fin 67) := ((univ \ I).filter (fun x => I.filter (bare x) = {a})).card
  by_cases h : (I.filter (fun a => p a = 3)).card = 9 ∧ ∃ b ∈ I, p b = 2
  · have hSmall := small G hG hNo I hI hLocal hSize hCut h
    exact (by decide : ¬ 5 ≤ 4) (hFive.ge.trans hSmall)
  · exact remaining G hG hNo I hI hLocal hSize hCut hFive hEdges h

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
