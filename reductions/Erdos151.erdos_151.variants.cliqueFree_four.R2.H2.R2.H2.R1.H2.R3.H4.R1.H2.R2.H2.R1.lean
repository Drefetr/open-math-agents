import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2

/-!
In the order-67 counterexample setting, each outsider contributes its number
of bare edges to an independent dominating set of anchors, capped at two.
For twelve anchors a sum below 84 forces exactly three outsiders with zero
bare contacts, at least 21 with one bare contact, and at least nine anchors
supporting two one-contact outsiders each. The remaining packing bounds
concern this three-outsider case and terminals of sizes nine to eleven.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1

open Finset SimpleGraph
open scoped Classical

/-- The shape of a shortfall for twelve independent dominating anchors.
An edge is bare when it lies in no triangle of the ambient graph. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
    (¬ ∃ S : Finset (Fin 67), 14 ≤ S.card ∧
      ∀ K, G.IsBigMaximalClique K → ¬ K ⊆ S) →
    let bare (x y : Fin 67) := G.Adj x y ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w y
    let contacts (K : Finset (Fin 67)) (x : Fin 67) := (K.filter (bare x)).card
    ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 12 →
      (∀ x ∉ I, ∃ a ∈ I, G.Adj x a) →
      let outside := univ \ I
      let residual := outside.filter fun x => contacts I x = 0
      let privateVertices := outside.filter fun x => contacts I x = 1
      let saturated := I.filter fun a => (privateVertices.filter fun x => bare x a).card = 2
      (∑ x ∈ outside, min (contacts I x) 2) ≤ 83 →
        residual.card = 3 ∧ 21 ≤ privateVertices.card ∧ 9 ≤ saturated.card

/-- The effective bare-contact bounds at nine, ten and eleven anchors. -/
def H2 : Prop :=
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
    ∀ I : Finset (Fin 67), G.IsIndepSet I → terminal I →
      ∀ j : ℕ, j ≤ 2 → I.card = 9 + j →
        (if j = 0 then 52 else if j = 1 then 63 else 74) ≤
          ∑ x ∈ univ \ I, min (contacts I x) 2

/-- The bound for twelve terminal anchors when precisely three outsiders
have zero bare contacts, at least 21 have one, and at least nine anchors
each support two one-contact outsiders. -/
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
    ∀ I : Finset (Fin 67), G.IsIndepSet I → terminal I → I.card = 12 →
      let outside := univ \ I
      let residual := outside.filter fun x => contacts I x = 0
      let privateVertices := outside.filter fun x => contacts I x = 1
      let saturated := I.filter fun a => (privateVertices.filter fun x => bare x a).card = 2
      residual.card = 3 → 21 ≤ privateVertices.card → 9 ≤ saturated.card →
        84 ≤ ∑ x ∈ outside, min (contacts I x) 2

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2.H2 := by
  classical
  intro shape small three G hK4 hDeg hMax hNo14
  dsimp only
  intro I hInd hTerminal j hSize
  by_cases hj : j ≤ 2
  · have bound := small G hK4 hDeg hMax hNo14 I hInd hTerminal j hj hSize
    split_ifs at bound ⊢ <;> omega
  · have hCap := hMax I hInd
    have hj3 : j = 3 := by omega
    subst j
    have hTwelve : I.card = 12 := by omega
    change 84 ≤ _
    apply Nat.le_of_not_gt
    intro hShort
    obtain ⟨hResidual, hPrivate, hSaturated⟩ :=
      shape G hK4 hNo14 I hInd hTwelve hTerminal.1 (Nat.le_of_lt_succ hShort)
    exact (Nat.not_lt_of_ge
      (three G hK4 hDeg hMax hNo14 I hInd hTerminal hTwelve hResidual hPrivate hSaturated)) hShort

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1
