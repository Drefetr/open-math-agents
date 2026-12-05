import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-! Split off the eleven-anchor profile with two size-one and nine saturated private groups. -/
namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

/-- Two size-one groups and nine saturated groups cannot support five residue vertices. -/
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
      R.card = 5 → (I.filter fun a => p a = 1).card = 2 ∧ (I.filter fun a => p a = 3).card = 9 → False

/-- The complementary private-group profiles at residue order five and five edges. -/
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
      R.card = 5 → e = 5 → ¬ profile → ¬ ((I.filter fun a => p a = 1).card = 2 ∧ (I.filter fun a => p a = 3).card = 9) → False

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  classical
  intro two remaining G hG hNo
  dsimp only
  intro I hi hLocal hSize hCut hFive hEdges hOld
  let bare (x y : Fin 67) := G.Adj x y ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w y
  let p (a : Fin 67) := ((univ \ I).filter (fun x => I.filter (bare x) = {a})).card
  by_cases h : (I.filter fun a => p a = 1).card = 2 ∧ (I.filter fun a => p a = 3).card = 9
  · exact two G hG hNo I hi hLocal hSize hCut hFive h
  · exact remaining G hG hNo I hi hLocal hSize hCut hFive hEdges hOld h

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
