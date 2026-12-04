import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1

/-! Packing bounds for local independent sets of nine, ten, and eleven vertices in the order-67 case. Each outsider contributes at most two bare contacts. -/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

/-- The packing floor of 52 for 9 ordinarily local independent anchors. -/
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
    ∀ I : Finset (Fin 67), G.IsIndepSet I → terminal I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (contacts I x) 2

/-- The packing floor of 63 for 10 ordinarily local independent anchors. -/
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
    ∀ I : Finset (Fin 67), G.IsIndepSet I → terminal I → I.card = 10 →
      63 ≤ ∑ x ∈ univ \ I, min (contacts I x) 2

/-- The packing floor of 74 for 11 ordinarily local independent anchors. -/
def H3 : Prop :=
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
      74 ≤ ∑ x ∈ univ \ I, min (contacts I x) 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1.H2 := by
  classical
  intro nine ten eleven G hK4 hDegree hIndep hNo14
  dsimp only
  intro I hI hLocal j hj hSize
  interval_cases j
  · exact nine G hK4 hDegree hIndep hNo14 I hI hLocal hSize
  · exact ten G hK4 hNo14 I hI hLocal hSize
  · exact eleven G hK4 hDegree hIndep hNo14 I hI hLocal hSize

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1
