import Order67TenResidueBaseGraph
import Order67TenResidueFormula
import Std.Tactic.BVDecide.LRAT

/-! Transport the tight residue to a covered base and use its exact CNF refutation. -/
namespace Erdos151.Order67

open Finset SimpleGraph Std.Sat Std.Tactic.BVDecide.LRAT
open TenResidueFormula

def tenResidueBaseCodes (paths : Bool) : List Nat :=
  if paths then residuePathsBaseCodes else residueMatchingBaseCodes

def tenResiduePinsCode (paths : Bool) : Nat := if paths then 2569 else 16897

abbrev TenResidueBaseCoverage : Prop :=
  ∀ (paths : Bool) (B : SimpleGraph (Fin 6)) [DecidableRel B.Adj], B.CliqueFree 4 →
    (∀ S : Finset (Fin 6), B.IsIndepSet S → S.card ≤ 3) →
    (∀ p ∈ residuePinPairs paths, Bare B p.1 p.2) →
    ∃ code ∈ tenResidueBaseCodes paths, ∃ p : Equiv.Perm (Fin 6),
      (∀ i j, residueBaseAdj (tenResiduePinsCode paths) i j =
        residueBaseAdj (tenResiduePinsCode paths) (p i) (p j)) ∧
      ∀ i j, decide (B.Adj i j) = residueBaseAdj code (p i) (p j)

/-- All admissible induced bases relabel to one of the 32 formula indices. -/
theorem ten_residue_base_coverage : TenResidueBaseCoverage := by
  intro paths B _ hClique hIndep hPins
  cases paths
  · exact residue_matching_graph_coverage B hClique hIndep
      (hPins (0, 1) (by decide)) (hPins (2, 3) (by decide)) (hPins (4, 5) (by decide))
  · exact residue_paths_graph_coverage B hClique hIndep
      (hPins (0, 1) (by decide)) (hPins (0, 4) (by decide)) (hPins (2, 3) (by decide))
      (hPins (2, 5) (by decide))

private theorem bare_pin (paths : Bool) (i j : Fin 6) :
    residueBaseAdj (tenResiduePinsCode paths) i j = true ↔
      (i, j) ∈ residuePinPairs paths ∨ (j, i) ∈ residuePinPairs paths := by
  revert paths i j
  decide +kernel

private theorem transport_residue_base {paths : Bool} {A : SimpleGraph (Fin 12)}
    [DecidableRel A.Adj] {code : Nat} (p : Equiv.Perm (Fin 6))
    (hPins : ∀ i j, residueBaseAdj (tenResiduePinsCode paths) i j =
      residueBaseAdj (tenResiduePinsCode paths) (p i) (p j))
    (hBase : ∀ i j, decide ((residueInducedBase A).Adj i j) = residueBaseAdj code (p i) (p j))
    (hBare : ∀ r ∈ residuePinPairs paths, Bare A (residueAnchorIndex r.1) (residueAnchorIndex r.2)) :
    ∃ q : Equiv.Perm (Fin 12),
      (∀ i j, residueBaseAdj code i j = decide ((A.comap q).Adj (residueAnchorIndex i) (residueAnchorIndex j))) ∧
      ∀ r ∈ residuePinPairs paths, Bare (A.comap q) (residueAnchorIndex r.1) (residueAnchorIndex r.2) := by
  classical
  let q := Equiv.Perm.viaFintypeEmbedding p.symm residueAnchorIndex
  have hq (i : Fin 6) : q (residueAnchorIndex i) = residueAnchorIndex (p.symm i) := by
    simp [q]
  refine ⟨q, ?_, ?_⟩
  · intro i j
    have h := (hBase (p.symm i) (p.symm j)).symm
    simp only [Equiv.apply_symm_apply] at h
    change residueBaseAdj code i j = decide (A.Adj (q (residueAnchorIndex i)) (q (residueAnchorIndex j)))
    simpa only [hq, residueInducedBase, comap_adj] using h
  · rintro ⟨i, j⟩ hr
    have hp := hPins (p.symm i) (p.symm j)
    simp only [Equiv.apply_symm_apply] at hp
    have h := (bare_pin paths i j).2 (Or.inl hr)
    rcases (bare_pin paths (p.symm i) (p.symm j)).1 (hp.trans h) with hForward | hBack
    · exact bare_comap (by simpa only [hq] using hBare (p.symm i, p.symm j) hForward)
    · have hb := hBare (p.symm j, p.symm i) hBack
      exact bare_comap (by
        rw [hq, hq]
        exact ⟨hb.1.symm, fun ⟨z, hzj, hzi⟩ => hb.2 ⟨z, hzi, hzj⟩⟩)

/-- Every tight residue with at least six bare endpoints yields a model of
one of the exact fixed-base formulas. -/
theorem ten_residue_yields_fixed_base_formula
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] (hClique : G.CliqueFree 4)
    (hIndep : ∀ S : Finset (Fin 12), G.IsIndepSet S → S.card ≤ 3)
    (hEdges : G.edgeFinset.card = 26) (hMany : 6 ≤ (bareIncidentVertices G).card) :
    ∃ (paths : Bool) (code : Nat), code ∈ tenResidueBaseCodes paths ∧
      ∃ a, (fixedBaseFormula paths (residueBaseAdj code)).Sat a := by
  classical
  obtain ⟨paths, e, he⟩ := residue_pin_relabeling
    (twelve_residue_six_bare_labels hClique hIndep hEdges hMany)
  let A := G.comap e
  have hAiso : A ≃g G := Iso.comap e G
  have hA : A.CliqueFree 4 := hClique.comap hAiso.isContained
  have hAI : ∀ S : Finset (Fin 12), A.IsIndepSet S → S.card ≤ 3 :=
    indep_bound_comap e.toEmbedding hIndep
  let B := residueInducedBase A
  have hB : B.CliqueFree 4 :=
    hA.comap (SimpleGraph.Embedding.comap residueAnchorIndex A).isContained
  have hBI : ∀ S : Finset (Fin 6), B.IsIndepSet S → S.card ≤ 3 :=
    indep_bound_comap residueAnchorIndex hAI
  obtain ⟨code, hCode, p, hPins, hBase⟩ := ten_residue_base_coverage paths B hB hBI (residue_base_pins he)
  obtain ⟨q, hBase', hPin⟩ := transport_residue_base p hPins hBase he
  let A' := A.comap q
  have hIso : A' ≃g G := (Iso.comap q A).trans hAiso
  have hEdges' : A'.edgeFinset.card = 26 := hIso.card_edgeFinset_eq.trans hEdges
  exact ⟨paths, code, hCode, fixedBaseFormula_sat A' (hClique.comap hIso.isContained)
    (indep_bound_comap q.toEmbedding hAI) hEdges' hBase' hPin⟩

/-- A checked trace for each of the 32 formulas excludes six bare endpoints
in a twelve-vertex, 26-edge residue of clique and independence number at most three. -/
theorem ten_residue_bare_incident_card_le_five_of_checked_traces
    (traces : Bool → Nat → Array IntAction)
    (hChecked : ∀ paths code, code ∈ tenResidueBaseCodes paths →
      check (traces paths code) (fixedBaseFormula paths (residueBaseAdj code)))
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] (hClique : G.CliqueFree 4)
    (hIndep : ∀ S : Finset (Fin 12), G.IsIndepSet S → S.card ≤ 3)
    (hEdges : G.edgeFinset.card = 26) : (bareIncidentVertices G).card ≤ 5 := by
  by_contra! hMany
  obtain ⟨paths, code, hCode, a, hSat⟩ := ten_residue_yields_fixed_base_formula G hClique hIndep hEdges (by omega)
  exact Bool.noConfusion (hSat.symm.trans (check_sound _ _ (hChecked paths code hCode) a))

end Erdos151.Order67
