import Order67NineAnchorForcedEdges

/-! Small witnesses certify upper bounds on ordinary unique vertices in a labeled residue. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

structure NineForcedEdgeWitness (n : Nat) where
  common : Fin n
  misses : Finset (Fin n)

structure NineUniqueExclusion (n : Nat) where
  first : Fin n
  second : Fin n
  firstWitness : NineForcedEdgeWitness n
  secondWitness : NineForcedEdgeWitness n

def nineForcedEdgeWitnessCheck {n : Nat} (B : SimpleGraph (Fin n)) [DecidableRel B.Adj]
    (x y : Fin n) (w : NineForcedEdgeWitness n) : Bool :=
  decide (B.Adj x y ∧ B.Adj w.common x ∧ B.Adj w.common y ∧ w.misses.card = 3 ∧
    B.IsIndepSet w.misses ∧ ∀ j ∈ w.misses, ¬ B.Adj x j ∧ ¬ B.Adj y j)

def nineUniqueExclusionCheck {n : Nat} (B : SimpleGraph (Fin n)) [DecidableRel B.Adj]
    (x : Fin n) (w : NineUniqueExclusion n) : Bool :=
  decide (B.Adj w.first w.second) && nineForcedEdgeWitnessCheck B x w.first w.firstWitness &&
    nineForcedEdgeWitnessCheck B x w.second w.secondWitness

def nineUniqueExcludedVertices {n : Nat} (B : SimpleGraph (Fin n)) [DecidableRel B.Adj]
    (data : List (Fin n × NineUniqueExclusion n)) : Finset (Fin n) :=
  ((data.filter fun (x, w) => nineUniqueExclusionCheck B x w).map Prod.fst).toFinset

open Classical in
private theorem forced_edge_of_witness {n : Nat} {G : SimpleGraph (Fin 67)} {R : Finset (Fin 67)}
    {B : SimpleGraph (Fin n)} [DecidableRel B.Adj] {f : Fin n ↪ Fin 67}
    (hR : univ.map f = R) (hRel : ∀ i j, G.Adj (f i) (f j) ↔ B.Adj i j)
    {x y : Fin n} {w : NineForcedEdgeWitness n} (h : nineForcedEdgeWitnessCheck B x y w = true) :
    NineAnchorForcedEdge G R (f x) (f y) := by
  unfold nineForcedEdgeWitnessCheck at h
  obtain ⟨hxy, hcx, hcy, hSize, hInd, hMiss⟩ := of_decide_eq_true h
  have hIn (i : Fin n) : f i ∈ R := hR ▸ mem_map.mpr ⟨i, mem_univ _, rfl⟩
  refine ⟨(hRel _ _).mpr hxy, ⟨f w.common, hIn _, (hRel _ _).mpr hcx, (hRel _ _).mpr hcy⟩,
    w.misses.map f, ?_, by simpa only [card_map] using hSize, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, _, rfl⟩ := mem_map.mp hj
    exact hIn i
  · intro i hi j hj hne hadj
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hi
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hj
    exact hInd hu hv (fun he => hne (congrArg f he)) ((hRel _ _).mp hadj)
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    exact ⟨fun h => (hMiss j hj).1 ((hRel _ _).mp h), fun h => (hMiss j hj).2 ((hRel _ _).mp h)⟩

open Classical in
/-- Every validated exclusion removes one possible ordinary unique vertex. -/
theorem nine_anchor_unique_sum_le_witness_budget {n : Nat}
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {B : SimpleGraph (Fin n)} [DecidableRel B.Adj]
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (f : Fin n ↪ Fin 67)
    (hR : univ.map f = residue (G := G) I)
    (hRel : ∀ i j, G.Adj (f i) (f j) ↔ B.Adj i j)
    (data : List (Fin n × NineUniqueExclusion n)) :
    (∑ a ∈ I, (ordinaryUnique (G := G) I (residue (G := G) I) a).card) ≤
      n - (nineUniqueExcludedVertices B data).card := by
  let R := residue (G := G) I
  let E := nineUniqueExcludedVertices B data
  refine (nine_anchor_ordinary_unique_sum_le_candidates hG hNo14 hI hSize).trans ?_
  have hSub : nineAnchorUniqueCandidates G R ⊆ (univ \ E).map f := by
    intro x hx
    obtain ⟨hxR, hxCan⟩ := mem_filter.mp hx
    change x ∈ residue (G := G) I at hxR
    rw [← hR] at hxR
    obtain ⟨i, _, rfl⟩ := mem_map.mp hxR
    refine mem_map.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    intro hi
    simp only [E, nineUniqueExcludedVertices, List.mem_toFinset, List.mem_map] at hi
    obtain ⟨⟨j, w⟩, hj, hji⟩ := hi
    change j = i at hji
    subst j
    have hCheck : nineUniqueExclusionCheck B i w = true := (List.mem_filter.mp hj).2
    simp only [nineUniqueExclusionCheck, Bool.and_eq_true, decide_eq_true_eq] at hCheck
    have hIn (j : Fin n) : f j ∈ R := by
      change f j ∈ residue (G := G) I
      rw [← hR]
      exact mem_map.mpr ⟨j, mem_univ _, rfl⟩
    exact hxCan (f w.first) (hIn _) (f w.second) (hIn _)
      (forced_edge_of_witness hR hRel hCheck.1.2) (forced_edge_of_witness hR hRel hCheck.2)
      ((hRel _ _).mpr hCheck.1.1)
  exact (card_le_card hSub).trans_eq (by rw [card_map, card_sdiff_of_subset (subset_univ _),
    card_univ, Fintype.card_fin])

end Erdos151.Order67
