import Order67FourFiveEighteenEdge49DegreeFour
import Order67FourFiveEighteenEdge49Root
import Order67NineAnchorDensityTwentyNine

/-! A 49-edge residue cannot have three ambient bare edges at a vertex. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

private theorem eighteen_independent_pair_of_not_adj {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {x y : V} (h : ¬ G.Adj x y) :
    G.IsIndepSet ({x, y} : Finset V) := by
  intro a ha b hb _ hab
  simp only [mem_coe, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact G.irrefl hab
  · exact h hab
  · exact h hab.symm
  · exact G.irrefl hab

open Classical in
theorem eighteen_edge49_no_three_isolated_neighbors {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card = 49)
    (hMin : ∀ x, 5 ≤ G.degree x) (v : Fin 18) {P : Finset (Fin 18)}
    (hPN : P ⊆ G.neighborFinset v) (hP : P.card = 3)
    (hIsolated : ∀ x ∈ P, ∀ y ∈ G.neighborFinset v, ¬G.Adj x y) : False := by
  let N := G.neighborFinset v
  let T := N \ P
  have hDis : Disjoint P T := disjoint_sdiff_self_right
  have hTClique : G.IsClique (T : Set (Fin 18)) := by
    intro x hx y hy hne
    by_contra hNo
    let Q := P ∪ {x, y}
    have hxT : x ∈ N ∧ x ∉ P := mem_sdiff.mp hx
    have hyT : y ∈ N ∧ y ∉ P := mem_sdiff.mp hy
    have hQCard : Q.card = 5 := by
      change (P ∪ ({x, y} : Finset (Fin 18))).card = 5
      have hSep : Disjoint P ({x, y} : Finset (Fin 18)) := by
        refine disjoint_left.mpr fun z hz hz' => ?_
        simp only [mem_insert, mem_singleton] at hz'
        rcases hz' with rfl | rfl
        · exact hxT.2 hz
        · exact hyT.2 hz
      rw [card_union_of_disjoint hSep, hP, card_insert_of_notMem (by simpa using hne), card_singleton]
    have hQI : G.IsIndepSet (Q : Set (Fin 18)) := by
      intro u hu w hw hDiff hAdj
      change u ∈ P ∪ ({x, y} : Finset (Fin 18)) at hu
      change w ∈ P ∪ ({x, y} : Finset (Fin 18)) at hw
      rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hw with hw | hw
      · exact hIsolated u hu w (hPN hw) hAdj
      · exact hIsolated u hu w (insert_subset hxT.1 (singleton_subset_iff.mpr hyT.1) hw) hAdj
      · exact hIsolated w hw u (insert_subset hxT.1 (singleton_subset_iff.mpr hyT.1) hu) hAdj.symm
      · have hu' : u = x ∨ u = y := by simpa using hu
        have hw' : w = x ∨ w = y := by simpa using hw
        rcases hu' with rfl | rfl <;> rcases hw' with rfl | rfl
        · exact G.irrefl hAdj
        · exact hNo hAdj
        · exact hNo hAdj.symm
        · exact G.irrefl hAdj
    have hSmall := four_five_independent_card_le_four hGc hQI
    omega
  have hTCap : T.card ≤ 2 := by
    by_contra! hLarge
    obtain ⟨Q, hQT, hQ⟩ := exists_subset_card_eq hLarge
    have hClique : G.IsNClique 3 Q := ⟨hTClique.subset (coe_subset.mpr hQT), hQ⟩
    exact hG _ (hClique.insert (a := v) fun x hx =>
      (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (hQT hx)).1)
  have hCount := card_sdiff_add_card_eq_card hPN
  change T.card + P.card = N.card at hCount
  have hN := (G.card_neighborFinset_eq_degree v)
  change N.card = G.degree v at hN
  have hVMin := hMin v
  have hv : G.degree v = 5 := by omega
  have hT : T.card = 2 := by omega
  have hPEdge : (G.induce (P : Set (Fin 18))).edgeFinset.card = 0 := by
    have hBot : G.induce (P : Set (Fin 18)) = ⊥ := by
      ext x y
      exact iff_of_false (hIsolated x.val x.property y.val (hPN y.property)) (by simp)
    simp [hBot]
  have hCross (x : Fin 18) (hx : x ∈ T) : (P.filter (G.Adj x)).card = 0 := by
    apply card_eq_zero.mpr
    ext y
    simp only [mem_filter, notMem_empty, iff_false]
    exact fun h => hIsolated y h.1 x (mem_sdiff.mp hx).1 h.2.symm
  have hPart := residue_induced_edge_partition (G := G) (R := N) (T := P) hPN
  change (G.induce (N : Set (Fin 18))).edgeFinset.card =
    (G.induce (P : Set (Fin 18))).edgeFinset.card + (G.induce (T : Set (Fin 18))).edgeFinset.card +
      ∑ x ∈ T, (P.filter (G.Adj x)).card at hPart
  have hTC := (G.induce (T : Set (Fin 18))).card_edgeFinset_le_card_choose_two
  have hTC' : (G.induce (T : Set (Fin 18))).edgeFinset.card ≤ T.card.choose 2 := by
    simpa using hTC
  rw [hT] at hTC'
  change (G.induce (T : Set (Fin 18))).edgeFinset.card ≤ 1 at hTC'
  rw [hPEdge, sum_eq_zero hCross, Nat.zero_add, Nat.add_zero] at hPart
  have hNC : (G.induce (N : Set (Fin 18))).edgeFinset.card ≤ 1 := hPart.trans_le hTC'
  have hFarCard : (Gᶜ.neighborFinset v).card = 12 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hFar := four_five_root_nonneighbor_edge_floor_of hG hGc v hFarCard
    (fun _ _ => residual_twelve_edges_ge_26)
  have hE := residual_root_edge_partition G v
  have hS := nine_anchor_root_neighbor_degree_sum (G := G) v
  dsimp only at hE hS
  have hSum : (∑ x ∈ N, (5 : Nat)) ≤ ∑ x ∈ N, G.degree x :=
    sum_le_sum (fun x _ => hMin x)
  rw [sum_const, smul_eq_mul, hN, hv] at hSum
  change (G.induce (G.neighborFinset v : Set (Fin 18))).edgeFinset.card ≤ 1 at hNC
  change 25 ≤ ∑ x ∈ N, G.degree x at hSum
  change G.edgeFinset.card = G.degree v +
    (G.induce (G.neighborFinset v : Set (Fin 18))).edgeFinset.card +
    (G.induce (Gᶜ.neighborFinset v : Set (Fin 18))).edgeFinset.card +
    ∑ x ∈ N,
      ((Gᶜ.neighborFinset v).filter (G.Adj x)).card at hE
  change (∑ x ∈ N, G.degree x) = N.card +
    2 * (G.induce (N : Set (Fin 18))).edgeFinset.card +
    ∑ x ∈ N, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card at hS
  change 26 ≤ (G.induce (Gᶜ.neighborFinset v : Set (Fin 18))).edgeFinset.card at hFar
  have hE0 : 49 = 5 + (G.induce (N : Set (Fin 18))).edgeFinset.card +
      (G.induce (Gᶜ.neighborFinset v : Set (Fin 18))).edgeFinset.card +
      (∑ x ∈ N, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card) := by
    simpa [hEdges, hv] using hE
  have hS0 : (∑ x ∈ N, G.degree x) = 5 +
      2 * (G.induce (N : Set (Fin 18))).edgeFinset.card +
      (∑ x ∈ N, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card) := by
    simpa [hN, hv] using hS
  have hIdentity : 49 + (G.induce (N : Set (Fin 18))).edgeFinset.card =
      (G.induce (Gᶜ.neighborFinset v : Set (Fin 18))).edgeFinset.card +
        (∑ x ∈ N, G.degree x) := by omega
  have hFarSum : 51 ≤ (G.induce (Gᶜ.neighborFinset v : Set (Fin 18))).edgeFinset.card +
      (∑ x ∈ N, G.degree x) := by omega
  omega

open Classical in
theorem nine_anchor_eighteen_edge49_bare_degree_le_two {G : SimpleGraph (Fin 67)} [DecidableRel G.Adj]
    {I : Finset (Fin 67)} (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (hOrder : (residue (G := G) I).card = 18)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 49)
    {x : Fin 67} (hx : x ∈ residue (G := G) I) :
    ((residue (G := G) I).filter (Bare G x)).card ≤ 2 := by
  let R := residue (G := G) I
  obtain ⟨B, hB, hBc, ⟨iso⟩⟩ := nine_anchor_actual_residue_iso hG hNo14 hI hSize hOrder
  have hBE : B.edgeFinset.card = 49 := iso.card_edgeFinset_eq.trans hEdges
  let v := iso.symm ⟨x, hx⟩
  have hv : (iso v).val = x := by simp [v]
  let e : Fin 18 ↪ Fin 67 := iso.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  have he : univ.map e = R := by
    ext y
    constructor
    · intro hy
      obtain ⟨j, _, rfl⟩ := mem_map.mp hy
      exact (iso j).property
    · intro hy
      obtain ⟨j, hj⟩ := iso.toEquiv.surjective ⟨y, hy⟩
      exact mem_map.mpr ⟨j, mem_univ _, congrArg Subtype.val hj⟩
  let A : Finset (Fin 18) := univ.filter fun j => Bare G x (e j)
  have hA : A.card = (R.filter (Bare G x)).card := by
    rw [← he, filter_map, card_map]
    rfl
  by_contra! hLarge
  change 2 < (R.filter (Bare G x)).card at hLarge
  obtain ⟨P, hPA, hP⟩ := exists_subset_card_eq (show 3 ≤ A.card by omega)
  have hPN : P ⊆ B.neighborFinset v := by
    intro j hj
    have hBare := (mem_filter.mp (hPA hj)).2.1
    apply (B.mem_neighborFinset _ _).mpr
    apply iso.map_rel_iff.mp
    change G.Adj (iso v).val (e j)
    simpa only [hv] using hBare
  apply eighteen_edge49_no_three_isolated_neighbors hB hBc hBE
    (eighteen_edge49_min_degree_ge_five hB hBc hBE) v hPN hP
  intro j hj k hk hAdj
  have hBare := (mem_filter.mp (hPA hj)).2
  have hxk := iso.map_rel_iff.mpr ((B.mem_neighborFinset _ _).mp hk)
  change G.Adj (iso v).val (e k) at hxk
  rw [hv] at hxk
  exact hBare.2 ⟨e k, hxk.symm, (iso.map_rel_iff.mpr hAdj).symm⟩

end Erdos151.Order67
