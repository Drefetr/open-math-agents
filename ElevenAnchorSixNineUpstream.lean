import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1
import Order67ElevenAnchorSixNine

/-! The published six-vertex exclusion at the exact OMA H3 interface. -/
namespace Erdos151.Order67.Submission.SixNine

open Finset SimpleGraph

private theorem no_safe_fourteen_bound {G : SimpleGraph (Fin 67)} (hK4 : G.CliqueFree 4)
    (hNo14 : ¬ ∃ S : Finset (Fin 67), 14 ≤ S.card ∧ ∀ K, G.IsBigMaximalClique K → ¬ K ⊆ S)
    (S : Finset (Fin 67)) (hSafe : Safe G S) : S.card ≤ 13 := by
  by_contra! hLarge
  exact hNo14 ⟨S, by omega, (Erdos151.Pack_Clique151Pivot_good_iff_free hK4 S).mp hSafe⟩

open Classical in
private theorem score_eq (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) :
    (∑ x ∈ univ \ I, min (bareContacts G I x) 2) =
      ∑ x ∈ univ \ I, min ((I.filter fun a =>
        G.Adj x a ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w a).card) 2 := by
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg (fun K : Finset (Fin 67) => min K.card 2)
  exact Finset.filter_congr (fun _ _ => Iff.rfl)

open Classical in
private theorem residue_eq (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) :
    TwelveAnchorFloor.residue (G := G) I =
      (univ \ I).filter (fun x => (I.filter fun a =>
        G.Adj x a ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w a) = ∅) := by
  apply Finset.filter_congr
  intro x _
  have eq : bareSupport G I x = I.filter (fun a =>
      G.Adj x a ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w a) :=
    Finset.filter_congr (fun _ _ => Iff.rfl)
  rw [eq]

open Classical in
theorem eleven_anchor_six_nine_upstream : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  classical
  intro G hG hNo
  dsimp only
  intro I hI hLocal hSize hCut hSix hEdges
  have bound := no_safe_fourteen_bound hG hNo
  have hScore := (score_eq G I).le.trans hCut
  rw [← residue_eq G I] at hSix hEdges
  exact eleven_anchor_six_nine_excluded hG bound hI hLocal hSize hScore hSix hEdges

end Erdos151.Order67.Submission.SixNine
