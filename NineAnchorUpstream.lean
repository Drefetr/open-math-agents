import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H1_R1
import Order67NineAnchorVerifiedFloor

/-! Research-side adapters for the parent floor, the order-18 boundary, and
the graph-to-cover implication of the staged nine-anchor reduction. -/
namespace Erdos151.Order67.Submission.Nine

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

private theorem effective_eq (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) :
    (∑ x ∈ univ \ I, min (support G I x).card 2) = ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  apply Finset.sum_congr rfl
  intro x _
  rw [support_eq, card_bareSupport]

theorem floor : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1.H1 := by
  classical
  intro G hK4 _ _ hNo14
  dsimp only
  intro I hI hLocal hSize
  change 52 ≤ ∑ x ∈ univ \ I, min (support G I x).card 2
  rw [effective_eq]
  exact effective_floor_at_local_nine hK4 (safe_bound hK4 hNo14) hI hLocal hSize

theorem boundary : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro G hK4 hNo14 I hI hSize
  dsimp only
  intro hLocal hEff
  change (∑ x ∈ univ \ I, min (support G I x).card 2) ≤ 51 at hEff
  rw [effective_eq] at hEff
  change ((univ \ I).filter fun x => support G I x = ∅).card = 18 ∧
    (G.induce (((univ \ I).filter fun x => support G I x = ∅) : Set (Fin 67))).edgeFinset.card = 49
  rw [residue_eq]
  exact nine_anchor_effective_fifty_one_forces_eighteen hK4 (safe_bound hK4 hNo14) hI hLocal hSize hEff

namespace Cover

def graph : Fin 3 → Array Nat := ![#[242,205,170,86,105,149,27,39],
  #[240,204,170,86,105,149,27,39], #[236,220,179,115,46,29,139,71]]

def adj (rows : Array Nat) (u v : Nat) := (rows[u]?.getD 0).testBit v

def edges (rows : Array Nat) := ((List.range 8).product (List.range 8)).filter fun (u,v) =>
  decide (u < v) && adj rows u v

def triangles (rows : Array Nat) := (edges rows).flatMap fun (u,v) => (List.range 8).filterMap fun w =>
  if v < w ∧ adj rows u w ∧ adj rows v w then some (u,v,w) else none

def eightCoverPairs (rows : Array Nat) := (edges rows).filter fun (u,v) =>
  (List.range 8).any (fun w => adj rows u w && adj rows v w) &&
  (List.range 8).any (fun w => !adj rows u w && !adj rows v w)

def eightCoverContains (mask : Nat) (p : Nat × Nat) := mask.testBit p.1 && mask.testBit p.2

def eightCoverLarge (m : Nat) := decide (3 ≤ ((List.range 8).filter m.testBit).length)

def eightCoverOptions (rows : Array Nat) := (List.range 256).filter fun m =>
  (triangles rows).all fun (u,v,w) => !(m.testBit u && m.testBit v && m.testBit w)


def Witness (j : Fin 3) (cap : Fin 8 → Nat) (budget : Nat) : Prop :=
  ∃ ms : List Nat,
    (∀ m ∈ ms, m ∈ eightCoverOptions (graph j)) ∧
    (∀ p ∈ eightCoverPairs (graph j), ∃ m ∈ ms, eightCoverContains m p = true) ∧
    (∀ v : Fin 8, ms.countP (fun m => m.testBit v.val) ≤ cap v) ∧
    ms.countP eightCoverLarge ≤ budget

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem tables_agree : ∀ j : Fin 3,
    Erdos151.Order67.eightCoverPairs (eightCoverGraphs j) = eightCoverPairs (graph j) ∧
    Erdos151.Order67.eightCoverOptions (eightCoverGraphs j) = eightCoverOptions (graph j) := by
  decide +kernel

theorem to_witness (j : Fin 3) (cap : Fin 8 → Nat) (budget : Nat) :
    EightUntouchedCover (eightCoverGraphs j) cap budget → Witness j cap budget := by
  rintro ⟨ms, hOptions, hPairs, hUse, hBudget⟩
  obtain ⟨hp, ho⟩ := tables_agree j
  rw [ho] at hOptions
  rw [hp] at hPairs
  exact ⟨ms, hOptions, hPairs, hUse, hBudget⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem atlas_labels (i : Fin 410) : i.val ∈ residualAtlasGood8 →
    ∃ j : Fin 3, triangleFreeTwelveOutside i = eightCoverGraphs j := by
  revert i
  decide +kernel

end Cover

theorem extract : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro G hK4 hNo14 I hI hSize
  dsimp only
  intro hLocal hEff hOrder hEdges
  change (∑ x ∈ univ \ I, min (support G I x).card 2) ≤ 51 at hEff
  rw [effective_eq] at hEff
  change ((univ \ I).filter fun x => support G I x = ∅).card = 18 at hOrder
  change (G.induce (((univ \ I).filter fun x => support G I x = ∅) : Set (Fin 67))).edgeFinset.card = 49 at hEdges
  rw [residue_eq] at hOrder hEdges
  change ∃ j : Fin 3, (∃ x : Fin 8, Cover.Witness j (fun y => if y = x then 1 else 2) 8) ∨
    Cover.Witness j (fun _ => 2) 2
  have bound := safe_bound hK4 hNo14
  obtain ⟨hExact, hOne, hThree, hRows⟩ :=
    nine_anchor_eighteen_actual_tight_ledger hK4 bound hI hLocal hSize hOrder hEdges hEff
  by_contra hAbsent
  apply nine_anchor_eighteen_excluded_of_exact_ledger _ hK4 bound hI hSize hOrder
    (ten_anchor_exact_ordinary_contacts_le_two hLocal hExact) hOne hThree hRows
  intro i hi
  obtain ⟨j, hj⟩ := Cover.atlas_labels i hi
  dsimp only
  rw [hj]
  exact ⟨fun x h => hAbsent ⟨j, Or.inl ⟨x, Cover.to_witness j _ _ h⟩⟩,
    fun h => hAbsent ⟨j, Or.inr (Cover.to_witness j _ _ h)⟩⟩

end Erdos151.Order67.Submission.Nine

#print axioms Erdos151.Order67.Submission.Nine.floor
#print axioms Erdos151.Order67.Submission.Nine.boundary
#print axioms Erdos151.Order67.Submission.Nine.extract
