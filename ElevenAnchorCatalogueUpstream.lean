import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Order67ElevenAnchorRemainingShapes

/-! The physical catalogue and eight exclusions imply the first two projection children. -/
namespace Erdos151.Order67.Submission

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

theorem eleven_projected_catalogue_upstream : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  classical
  intro G hK4 hNo14
  dsimp only
  intro I hI hLocal hSize hCut
  have bound := no_safe_fourteen_bound hK4 hNo14
  have h := eleven_anchor_actual_profile_mem_catalogue hK4 bound hI hLocal hSize
    ((score_eq G I).le.trans hCut)
  have p := eleven_anchor_catalogue_projects h
  rw [score_eq, residue_eq] at p
  exact p

theorem eleven_physical_exclusions_upstream : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  classical
  intro G hK4 hNo14
  dsimp only
  intro I hI hLocal hSize hCut excluded
  have bound := no_safe_fourteen_bound hK4 hNo14
  have score := (score_eq G I).le.trans hCut
  rw [← residue_eq] at excluded
  rcases excluded with h4 | ⟨h5, he⟩ | ⟨h6, he⟩
  · exact eleven_anchor_four_residue_impossible hK4 bound hI hLocal hSize score h4
  · rcases he with h4 | h6 | h7
    · exact eleven_anchor_five_four_residue_impossible hK4 bound hI hLocal hSize score h5 h4
    · exact eleven_anchor_five_six_residue_impossible hK4 bound hI hLocal hSize score h5 h6
    · exact eleven_anchor_five_seven_residue_impossible hK4 bound hI hLocal hSize score h5 h7
  · rcases he with h6e | h7 | h8 | h10
    · exact eleven_anchor_six_six_excluded hK4 bound hI hLocal hSize score h6 h6e
    · exact eleven_anchor_six_seven_excluded hK4 bound hI hLocal hSize score h6 h7
    · exact eleven_anchor_six_eight_excluded hK4 bound hI hLocal hSize score h6 h8
    · exact eleven_anchor_six_ten_excluded hK4 bound hI hLocal hSize score h6 h10

end Erdos151.Order67.Submission

#print axioms Erdos151.Order67.Submission.eleven_projected_catalogue_upstream
#print axioms Erdos151.Order67.Submission.eleven_physical_exclusions_upstream
