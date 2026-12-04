import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1

/-! Order-67 eleven-anchor packing via the five-vertex residual exchange. -/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1

open Finset SimpleGraph
open scoped Classical

/-- The low-sum eleven-anchor configurations reduce to a five-vertex residue
whose only anchor neighbours are two distinguished old anchors. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 14) →
    (∀ K : Finset (Fin 67), G.IsIndepSet K → K.card ≤ 12) →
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
      ∃ (R : Finset (Fin 67)) (a b : Fin 67), a ∈ I ∧ b ∈ I ∧ a ≠ b ∧
        Disjoint I R ∧ R.card = 5 ∧
        (∀ r ∈ R, ∀ x ∈ I, G.Adj r x → x = a ∨ x = b) ∧
        (∀ r ∈ R, G.Adj a r) ∧
        ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)

/-- Replacing two anchors by the five-vertex residue gives a safe fourteen-set. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 67)), G.CliqueFree 4 →
    ∀ (I R : Finset (Fin 67)) (a b : Fin 67), G.IsIndepSet I → I.card = 11 →
      a ∈ I → b ∈ I → a ≠ b → Disjoint I R → R.card = 5 →
      (∀ r ∈ R, ∀ x ∈ I, G.Adj r x → x = a ∨ x = b) →
      (∀ r ∈ R, G.Adj a r) →
      (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)) →
      ∃ S : Finset (Fin 67), 14 ≤ S.card ∧ ∀ K, G.IsBigMaximalClique K → ¬ K ⊆ S

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1.H3 := by
  classical
  intro classify exchange G hK4 hDegree hMax hNo14
  dsimp only
  intro I hI hLocal hSize
  apply Nat.le_of_not_gt
  intro hShort
  obtain ⟨R, a, b, ha, hb, hab, hDis, hFive, hLinks, hCommon, hTri⟩ :=
    classify G hK4 hDegree hMax hNo14 I hI hLocal hSize (Nat.le_of_lt_succ hShort)
  exact hNo14 (exchange G hK4 I R a b hI hSize ha hb hab hDis hFive hLinks hCommon hTri)

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1
