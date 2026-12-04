import Order67ResidualDensityTwelveFourRootSemantics

/-! Transfer forbidden patterns through independent root-side labelings. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- Count contacts to a physical side using any bijective finite labeling. -/
theorem residual_labeled_filter_card {n k : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj]
    (e : Fin k ↪ Fin n) (P : Finset (Fin n)) (hP : univ.map e = P) (x : Fin n) :
    (P.filter (G.Adj x)).card = (univ.filter (fun i => G.Adj x (e i))).card := by
  rw [← hP, filter_map, card_map]
  rfl

open Classical in
/-- A labeled cross-neighborhood has no triangle in the outside graph. -/
theorem residual_root_labeled_row_triangle_free {n s d : Nat} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) (outside : Array Nat)
    (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n)
    (hside : ∀ a b, G.Adj (eS a) (eS b) ↔ (atlasGraphOfRows outside)ᶜ.Adj a b)
    (i : Fin d) (M : Finset (Fin s))
    (hM : ∀ a, a ∈ M ↔ G.Adj (eN i) (eS a)) :
    (atlasGraphOfRows outside)ᶜ.CliqueFreeOn (M : Set (Fin s)) 3 := by
  have heq : G.comap eS = (atlasGraphOfRows outside)ᶜ := by
    ext a b
    exact hside a b
  intro T hT hcl
  have hcl' : (G.comap eS).IsNClique 3 T := heq.symm ▸ hcl
  have hphys : G.IsNClique 3 (T.map eS) := hcl'.map.mono (map_comap_le eS G)
  apply hG _ (hphys.insert (a := eN i) ?_)
  intro w hw
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hw
  exact (hM a).mp (hT ha)

open Classical in
/-- An adjacent pair of labeled neighbors has an independent common selection. -/
theorem residual_root_labeled_common_independent {n s d : Nat} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) (outside : Array Nat)
    (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n)
    (hside : ∀ a b, G.Adj (eS a) (eS b) ↔ (atlasGraphOfRows outside)ᶜ.Adj a b)
    {i j : Fin d} (hij : G.Adj (eN i) (eN j)) (M N : Finset (Fin s))
    (hM : ∀ a, a ∈ M ↔ G.Adj (eN i) (eS a))
    (hN : ∀ a, a ∈ N ↔ G.Adj (eN j) (eS a)) :
    (atlasGraphOfRows outside)ᶜ.IsIndepSet ((M ∩ N : Finset (Fin s)) : Set (Fin s)) := by
  intro a ha b hb hab
  intro hAB
  have hphys := residual_cut_adjacent_pair_common_independent hG hij (univ : Finset (Fin n))
  apply hphys ?_ ?_ (eS.injective.ne hab) ((hside a b).mpr hAB)
  · simp only [mem_coe, mem_filter, mem_univ, true_and]
    exact ⟨(hM a).mp (mem_inter.mp ha).1, (hN a).mp (mem_inter.mp ha).2⟩
  · simp only [mem_coe, mem_filter, mem_univ, true_and]
    exact ⟨(hM b).mp (mem_inter.mp hb).1, (hN b).mp (mem_inter.mp hb).2⟩

open Classical in
/-- A nonadjacent pair of labeled neighbors has a clique among its common misses. -/
theorem residual_root_labeled_common_misses_clique {n s d : Nat} {G : SimpleGraph (Fin n)}
    (hGc : Gᶜ.CliqueFree 4) (outside : Array Nat)
    (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n)
    (hside : ∀ a b, G.Adj (eS a) (eS b) ↔ (atlasGraphOfRows outside)ᶜ.Adj a b)
    (hdisj : ∀ i a, eN i ≠ eS a)
    {i j : Fin d} (hij : i ≠ j) (hmiss : ¬ G.Adj (eN i) (eN j)) (M N : Finset (Fin s))
    (hM : ∀ a, a ∈ M ↔ G.Adj (eN i) (eS a))
    (hN : ∀ a, a ∈ N ↔ G.Adj (eN j) (eS a)) :
    (atlasGraphOfRows outside)ᶜ.IsClique (((M ∪ N)ᶜ : Finset (Fin s)) : Set (Fin s)) := by
  intro a ha b hb hab
  have ha' : a ∉ M ∧ a ∉ N := by simpa using ha
  have hb' : b ∉ M ∧ b ∉ N := by simpa using hb
  have hphys := residual_cut_nonadjacent_pair_common_misses_clique hGc
    (eN.injective.ne hij) hmiss ((univ : Finset (Fin s)).map eS)
    (by intro h; obtain ⟨a, _, ha⟩ := mem_map.mp h; exact hdisj i a ha.symm)
    (by intro h; obtain ⟨a, _, ha⟩ := mem_map.mp h; exact hdisj j a ha.symm)
  apply (hside a b).mp (hphys ?_ ?_ (eS.injective.ne hab))
  · simp only [mem_coe, mem_filter, mem_map, mem_univ, true_and]
    refine ⟨⟨a,rfl⟩, ?_, ?_⟩
    · intro h; exact ha'.1 ((hM a).mpr h)
    · intro h; exact ha'.2 ((hN a).mpr h)
  · simp only [mem_coe, mem_filter, mem_map, mem_univ, true_and]
    refine ⟨⟨b,rfl⟩, ?_, ?_⟩
    · intro h; exact hb'.1 ((hM b).mpr h)
    · intro h; exact hb'.2 ((hN b).mpr h)

open Classical in
/-- The encoded cross-neighborhood of a labeled root neighbor. -/
noncomputable def residualRootLabeledSelection {n s d : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n) (i : Nat) : Finset (Fin s) :=
  if hi : i < d then univ.filter (fun a => G.Adj (eN ⟨i, hi⟩) (eS a)) else ∅

open Classical in
/-- Construct the generic checked cut model from physical labeled graph sides,
with only the degree and total crossing inequalities left explicit. -/
theorem residual_root_labeled_cut_model {n s d budget : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (outside neighbors : Array Nat)
    (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n)
    (hside : ∀ a b, G.Adj (eS a) (eS b) ↔ (atlasGraphOfRows outside)ᶜ.Adj a b)
    (hneighbor : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows neighbors).Adj i j)
    (hdisj : ∀ i a, eN i ≠ eS a)
    (hdegree : ∀ i < d, d - 1 - residualRootNeighborDegree d neighbors i ≤
      (residualRootLabeledSelection G eS eN i).card)
    (hbudget : ((List.range d).map fun i => (residualRootLabeledSelection G eS eN i).card).sum ≤ budget) :
    ResidualRootCutModel s d outside neighbors budget
      (fun i => rootMaskCode (residualRootLabeledSelection G eS eN i)) := by
  apply residual_root_cut_model_of_sets outside neighbors (residualRootLabeledSelection G eS eN)
  · intro i hi
    exact residual_root_mask_code_card _
  · exact hdegree
  · intro i hi
    apply residual_root_labeled_row_triangle_free hG outside eS eN hside ⟨i, hi⟩
    intro a
    simp [residualRootLabeledSelection, hi]
  · intro i j hi hj hij hadj
    have hij' : G.Adj (eN ⟨i, hi⟩) (eN ⟨j, hj⟩) :=
      (hneighbor ⟨i, hi⟩ ⟨j, hj⟩).mpr ((residualRootAdj_iff neighbors _ _).mp hadj)
    apply residual_root_labeled_common_independent hG outside eS eN hside hij'
    · intro a; simp [residualRootLabeledSelection, hi]
    · intro a; simp [residualRootLabeledSelection, hj]
  · intro i j hi hj hij hnon
    have hij' : (⟨i, hi⟩ : Fin d) ≠ ⟨j, hj⟩ := by intro h; exact hij (congrArg Fin.val h)
    have hmiss : ¬ G.Adj (eN ⟨i, hi⟩) (eN ⟨j, hj⟩) := by
      intro h
      have hb := (residualRootAdj_iff neighbors ⟨i, hi⟩ ⟨j, hj⟩).mpr
        ((hneighbor ⟨i, hi⟩ ⟨j, hj⟩).mp h)
      rw [hnon] at hb
      contradiction
    apply residual_root_labeled_common_misses_clique hGc outside eS eN hside hdisj hij' hmiss
    · intro a; simp [residualRootLabeledSelection, hi]
    · intro a; simp [residualRootLabeledSelection, hj]
  · exact hbudget

end Erdos151.Order67
