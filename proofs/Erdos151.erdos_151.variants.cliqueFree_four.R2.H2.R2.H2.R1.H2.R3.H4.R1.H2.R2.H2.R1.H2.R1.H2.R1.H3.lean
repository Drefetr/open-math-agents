import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! In a twelve-vertex graph with no four-clique, no independent four-set, and
26 edges, a vertex with three bare neighbours would force the degree sum above 52.
Adapted from the Erdos 151 research modules Order67BareEdges, Order67OrdinaryEnlargement,
and Order67TenResidueBareDegree at 2f29de8bf80ba5b2a7b6725d17ae2d54b6bca278. -/
namespace TenAnchorTightResidue

open Finset SimpleGraph

def Bare {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  G.Adj u v ∧ ¬ ∃ w, G.Adj w u ∧ G.Adj w v

/-- The number of ambient bare edges incident to a vertex. -/
noncomputable def bareDegree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact (univ.filter (Bare G v)).card

private theorem indep_insert_of_misses {V : Type*} [DecidableEq V] {G : SimpleGraph V} {I : Finset V} {x : V}
    (hI : G.IsIndepSet I) (hMiss : ∀ a ∈ I, ¬ G.Adj x a) :
    G.IsIndepSet (↑(insert x I) : Set V) := by
  intro u hu v hv hne hAdj
  change u ∈ insert x I at hu
  change v ∈ insert x I at hv
  rcases mem_insert.mp hu with rfl | huI
  · rcases mem_insert.mp hv with rfl | hvI
    · exact hne rfl
    · exact hMiss v hvI hAdj
  · rcases mem_insert.mp hv with rfl | hvI
    · exact hMiss u huI hAdj.symm
    · exact hI huI hvI hne hAdj



private theorem independent_pair_of_not_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (h : ¬ G.Adj x y) : G.IsIndepSet ({x, y} : Finset V) := by
  intro a ha b hb _ hab
  simp only [mem_coe, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact G.irrefl hab
  · exact h hab
  · exact h hab.symm
  · exact G.irrefl hab

/-- The order-twelve residual graphs with 26 edges and with neither a clique
nor an independent four have bare degree at most two. -/
theorem twelve_residue_bare_degree_le_two {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hClique : G.CliqueFree 4) (hIndep : ∀ T : Finset (Fin 12), G.IsIndepSet T → T.card ≤ 3)
    (hEdges : G.edgeFinset.card = 26) (x : Fin 12) : bareDegree G x ≤ 2 := by
  classical
  by_contra! hLarge
  let A := univ.filter (Bare G x)
  let S := univ \ insert x A
  let N := G.neighborFinset
  have hBare (v : Fin 12) (hv : v ∈ A) : Bare G x v := (mem_filter.mp hv).2
  have hxA : x ∉ A := fun hx => G.irrefl (hBare x hx).1
  have hAI : G.IsIndepSet A := by
    intro u hu v hv _ huv
    exact (hBare u hu).2 ⟨v, (hBare v hv).1.symm, huv.symm⟩
  have hACard : A.card = 3 := by
    have hUpper := hIndep A hAI
    change 2 < A.card at hLarge
    omega
  have hN : N x = A := by
    ext v
    rw [G.mem_neighborFinset]
    refine ⟨fun h => ?_, fun h => (hBare v h).1⟩
    by_contra hv
    have hMiss (u : Fin 12) (hu : u ∈ A) : ¬ G.Adj v u :=
      fun hvu => (hBare u hu).2 ⟨v, h.symm, hvu⟩
    have hI := indep_insert_of_misses hAI hMiss
    have hCard := hIndep (insert v A) hI
    rw [card_insert_of_notMem hv, hACard] at hCard
    omega
  have hXDegree : G.degree x = 3 := by
    rw [← G.card_neighborFinset_eq_degree]
    change (N x).card = 3
    rw [hN, hACard]
  have hSCard : S.card = 8 := by
    rw [show S = univ \ insert x A by rfl, card_sdiff, inter_univ, card_insert_of_notMem hxA, hACard]
    decide
  have hXMiss (z : Fin 12) (hz : z ∈ S) : ¬ G.Adj x z := by
    intro h
    have hMem : z ∈ N x := (G.mem_neighborFinset x z).mpr h
    exact (mem_sdiff.mp hz).2 (mem_insert_of_mem (hN ▸ hMem))
  have hXNot : x ∉ S := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hDIS : Disjoint S A := Finset.disjoint_left.mpr fun _ hz ha =>
    (mem_sdiff.mp hz).2 (mem_insert_of_mem ha)
  have hMeet (z : Fin 12) (hz : z ∈ S) : 1 ≤ (N z ∩ A).card := by
    by_contra! h
    have hNo (a : Fin 12) (ha : a ∈ A) : ¬ G.Adj z a := by
      intro hadj
      have hp : 0 < (N z ∩ A).card := card_pos.mpr
        ⟨a, mem_inter.mpr ⟨(G.mem_neighborFinset z a).mpr hadj, ha⟩⟩
      omega
    have hzA := Finset.disjoint_left.mp hDIS hz
    have hCard := hIndep (insert z A) (indep_insert_of_misses hAI hNo)
    rw [card_insert_of_notMem hzA, hACard] at hCard
    omega
  have hWithin (z : Fin 12) (hz : z ∈ S) : 4 ≤ (N z ∩ S).card := by
    let T := (S.erase z).filter fun v => ¬ G.Adj z v
    have hT : G.IsClique (T : Set (Fin 12)) := by
      intro u hu v hv hne
      by_contra huv
      obtain ⟨huErase, hzu⟩ := mem_filter.mp hu
      obtain ⟨hvErase, hzv⟩ := mem_filter.mp hv
      have hPair : G.IsIndepSet ({u, v} : Finset (Fin 12)) := independent_pair_of_not_adj huv
      have hTriple := indep_insert_of_misses (x := z) hPair (by
        intro a ha
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact hzu
        · exact hzv)
      have hTripleS : insert z ({u, v} : Finset (Fin 12)) ⊆ S := by
        intro a ha
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact hz
        · exact mem_of_mem_erase huErase
        · exact mem_of_mem_erase hvErase
      have hSafe := indep_insert_of_misses (x := x) hTriple (fun a ha =>
        hXMiss a (hTripleS ha))
      have hCount := hIndep _ hSafe
      rw [card_insert_of_notMem (fun hx => hXNot (hTripleS hx))] at hCount
      simp [hne, (mem_erase.mp huErase).1.symm, (mem_erase.mp hvErase).1.symm] at hCount
    have hTCard : T.card ≤ 3 := by
      by_contra! hTooLarge
      obtain ⟨F, hFT, hFCard⟩ := exists_subset_card_eq (show 4 ≤ T.card by omega)
      exact hClique F ⟨hT.subset hFT, hFCard⟩
    have hHits : (S.erase z).filter (G.Adj z) = N z ∩ S := by
      ext v
      simp only [mem_filter, mem_erase, mem_inter, N, G.mem_neighborFinset]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.ne.symm, h.2⟩, h.1⟩⟩
    have hCount := card_filter_add_card_filter_not (s := S.erase z) (G.Adj z)
    rw [hHits, card_erase_of_mem hz, hSCard] at hCount
    change (N z ∩ S).card + T.card = 7 at hCount
    omega
  have hCross : 8 ≤ ∑ z ∈ S, (N z ∩ A).card := by
    simpa [hSCard] using sum_le_sum (s := S) hMeet
  have hSDegree (z : Fin 12) (hz : z ∈ S) : 4 + (N z ∩ A).card ≤ G.degree z := by
    have hDis := hDIS.mono (inter_subset_right : N z ∩ S ⊆ S) (inter_subset_right : N z ∩ A ⊆ A)
    have hSub : (N z ∩ S) ∪ (N z ∩ A) ⊆ N z := union_subset inter_subset_left inter_subset_left
    have hBudget := card_le_card hSub
    rw [card_union_of_disjoint hDis] at hBudget
    have hCount : (N z).card = G.degree z := G.card_neighborFinset_eq_degree z
    have := hWithin z hz
    omega
  have hADegree (v : Fin 12) (hv : v ∈ A) : 1 + (N v ∩ S).card ≤ G.degree v := by
    have hSub : insert x (N v ∩ S) ⊆ N v :=
      insert_subset_iff.mpr ⟨(G.mem_neighborFinset v x).mpr (hBare v hv).1.symm, inter_subset_left⟩
    have hBudget := card_le_card hSub
    rw [card_insert_of_notMem (fun hx => hXNot (mem_inter.mp hx).2)] at hBudget
    have hCount : (N v).card = G.degree v := G.card_neighborFinset_eq_degree v
    omega
  have hCrossEq : (∑ z ∈ S, (N z ∩ A).card) = ∑ v ∈ A, (N v ∩ S).card := by
    have hFilter (v : Fin 12) (T : Finset (Fin 12)) : N v ∩ T = T.filter (G.Adj v) := by
      ext w
      simp [N, and_comm]
    have hCount (v : Fin 12) (T : Finset (Fin 12)) :
        (N v ∩ T).card = ∑ w ∈ T, if G.Adj v w then (1 : Nat) else 0 := by
      rw [hFilter, card_eq_sum_ones, sum_filter]
    simp_rw [hCount]
    rw [sum_comm]
    exact sum_congr rfl (fun a _ => sum_congr rfl (fun z _ => by simp only [G.adj_comm z a]))
  have hSLower := sum_le_sum hSDegree
  have hALower := sum_le_sum hADegree
  rw [sum_add_distrib, sum_const, smul_eq_mul, hSCard] at hSLower
  rw [sum_add_distrib, sum_const, smul_eq_mul, hACard, ← hCrossEq] at hALower
  have hSplit := sum_sdiff (f := fun v => G.degree v) (subset_univ (insert x A))
  change (∑ v ∈ S, G.degree v) + (∑ v ∈ insert x A, G.degree v) = ∑ v, G.degree v at hSplit
  rw [sum_insert hxA, hXDegree, G.sum_degrees_eq_twice_card_edges, hEdges] at hSplit
  omega

end TenAnchorTightResidue

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H2_R1.H3 := by
  classical
  intro B inst hClique hInd hEdges
  dsimp only
  intro x
  refine (le_of_eq ?_).trans (TenAnchorTightResidue.twelve_residue_bare_degree_le_two hClique hInd hEdges x)
  apply congrArg Finset.card
  exact Finset.filter_congr (fun _ _ => Iff.rfl)
