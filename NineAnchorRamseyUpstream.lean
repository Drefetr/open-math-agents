import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H1_R1
import Order67NineAnchorRamseyFloor

/-! The global Ramsey lower bound discharges the staged contact-cover implication. -/
namespace Erdos151.Order67.Submission.NineRamsey
open Finset SimpleGraph TwelveAnchorFloor
open scoped Classical

private theorem safe_bound {G : SimpleGraph (Fin 67)} (hK4 : G.CliqueFree 4)
    (hNo14 : ¬ ∃ S : Finset (Fin 67), 14 ≤ S.card ∧ ∀ K, G.IsBigMaximalClique K → ¬ K ⊆ S) :
    ∀ S, Safe G S → S.card ≤ 13 := by
  intro S hS
  by_contra! hLarge
  exact hNo14 ⟨S, by omega, (Erdos151.Pack_Clique151Pivot_good_iff_free hK4 S).mp hS⟩

private noncomputable def support (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (x : Fin 67) :=
  I.filter fun y => G.Adj x y ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w y

private theorem support_eq (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (x : Fin 67) :
    support G I x = bareSupport G I x := by
  unfold support bareSupport
  exact Finset.filter_congr fun _ _ => Iff.rfl

private theorem residue_eq (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) :
    ((univ \ I).filter fun x => support G I x = ∅) = residue (G := G) I := by
  unfold Erdos151.Order67.TwelveAnchorFloor.residue
  exact Finset.filter_congr fun x _ => by rw [support_eq]

theorem contact_cover_from_ramsey_minimum : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro G hK4 hNo14 I hI hSize
  dsimp only
  intro hLocal hEff hOrder hEdges
  change ((univ \ I).filter fun x => support G I x = ∅).card = 18 at hOrder
  change (G.induce (((univ \ I).filter fun x => support G I x = ∅) : Set (Fin 67))).edgeFinset.card = 49 at hEdges
  rw [residue_eq] at hOrder hEdges
  have hLower := nine_anchor_eighteen_edges_ge_fifty hK4 (safe_bound hK4 hNo14) hI hSize hOrder
  exact False.elim (by omega)

end Erdos151.Order67.Submission.NineRamsey
