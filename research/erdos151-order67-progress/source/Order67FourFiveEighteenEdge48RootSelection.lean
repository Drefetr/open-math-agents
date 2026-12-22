import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Order67FourFiveEighteenEdge48Cycle

/-! Root selection for an eighteen-vertex `(4,5)` graph of size 48. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- Every eight-vertex four-clique-free graph of independence number at most
two has at least sixteen edges. The complement has maximum degree three. -/
theorem four_three_eight_induced_edges_ge_sixteen {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.CliqueFree 4) {S : Finset V} (hS : S.card = 8)
    (hInd : ∀ T ⊆ S, G.IsIndepSet T → T.card ≤ 2) :
    16 ≤ (G.induce (S : Set V)).edgeFinset.card := by
  have hDeg (x : V) (hx : x ∈ S) : (S.filter (Gᶜ.Adj x)).card ≤ 3 := by
    let N := S.filter (Gᶜ.Adj x)
    have hClique : G.IsClique (N : Set V) := by
      intro y hy z hz hne
      by_contra hNot
      obtain ⟨hyS, hxy⟩ := mem_filter.mp (show y ∈ N from hy)
      obtain ⟨hzS, hxz⟩ := mem_filter.mp (show z ∈ N from hz)
      let T : Finset V := {x, y, z}
      have hT : T ⊆ S := by
        simp only [T, insert_subset_iff, singleton_subset_iff]
        exact ⟨hx, hyS, hzS⟩
      have hPair : Gᶜ.IsNClique 2 ({y, z} : Finset V) := by
        refine ⟨?_, by simp [hne]⟩
        simp only [coe_insert, coe_singleton, isClique_pair]
        exact fun _ => (G.compl_adj _ _).mpr ⟨hne, hNot⟩
      have hTri : Gᶜ.IsNClique 3 T := hPair.insert (a := x) (by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact hxy
        · exact hxz)
      have hTriple : G.IsIndepSet T := by simpa only [isClique_compl] using hTri.1
      have h := hInd T hT hTriple
      have hCard := hTri.2
      omega
    by_contra! hLarge
    obtain ⟨U, hUN, hCard⟩ := exists_subset_card_eq (show 4 ≤ N.card from hLarge)
    exact hG U ⟨fun _ ha _ hb hne => hClique (hUN ha) (hUN hb) hne, hCard⟩
  have hSum := sum_le_sum hDeg
  rw [residue_internal_degree_sum, sum_const, smul_eq_mul, hS] at hSum
  have hTotal := complement_induced_edges_total G S
  rw [hS] at hTotal
  omega

private theorem edge48_turan_degree : ∀ x : Fin 6, (turanGraph 6 3).degree x = 4 := by
  decide +kernel

open Classical in
/-- A degree-five root sees at least two units of neighbor degree excess. -/
theorem four_five_eighteen_edge48_excess_root_exists {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card = 48) :
    ∃ v : Fin 18, G.degree v = 5 ∧ 27 ≤ ∑ y ∈ G.neighborFinset v, G.degree y := by
  have hMin := four_five_eighteen_sparse_degree_ge_five hG hGc hEdges.le
  let H := (univ : Finset (Fin 18)).filter (fun x => 6 ≤ G.degree x)
  let L := (univ : Finset (Fin 18)) \ H
  have hH (x : Fin 18) : x ∈ H ↔ 6 ≤ G.degree x := by simp [H]
  have hL (x : Fin 18) : x ∈ L ↔ G.degree x = 5 := by
    have := hMin x
    simp only [L, mem_sdiff, mem_univ, true_and, hH]
    omega
  have hDis : Disjoint H L := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have hJoin : H ∪ L = univ := union_sdiff_of_subset (subset_univ H)
  have hCount : (∑ x : Fin 18, (5 + if x ∈ H then 1 else 0 : Nat)) = 90 + H.card := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin, ← sum_filter]
    have hf : univ.filter (fun x : Fin 18 => x ∈ H) = H := by ext x; simp
    rw [hf, sum_const, smul_eq_mul, mul_one]
  have hHcap : H.card ≤ 6 := by
    have h := sum_le_sum (s := (univ : Finset (Fin 18)))
      (f := fun x => 5 + if x ∈ H then 1 else 0) (g := fun x => G.degree x) (fun x _ => by
        by_cases hx : x ∈ H
        · simpa [hx] using (hH x).mp hx
        · simpa [hx] using hMin x)
    rw [hCount, G.sum_degrees_eq_twice_card_edges, hEdges] at h
    omega
  by_contra! hNone
  have hLocal (x : Fin 18) (hx : x ∈ L) : (∑ y ∈ G.neighborFinset x, G.degree y) ≤ 26 := by
    have := hNone x ((hL x).mp hx)
    omega
  have hMax (x : Fin 18) : G.degree x ≤ 6 := by
    by_contra! hx
    have hSub : G.neighborFinset x ⊆ H := by
      intro y hy
      by_contra hyH
      have hyL : y ∈ L := mem_sdiff.mpr ⟨mem_univ _, hyH⟩
      let N := G.neighborFinset y
      have hxN : x ∈ N := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hy).symm
      have hN : N.card = 5 := (G.card_neighborFinset_eq_degree y).trans ((hL y).mp hyL)
      have hRest := sum_le_sum (s := N.erase x) (fun z _ => hMin z)
      rw [sum_const, smul_eq_mul, card_erase_of_mem hxN, hN] at hRest
      have hSum := sum_erase_add (s := N) (fun z => G.degree z) hxN
      have hyLoc := hLocal y hyL
      change (∑ z ∈ N, G.degree z) ≤ 26 at hyLoc
      omega
    have h := card_le_card hSub
    rw [G.card_neighborFinset_eq_degree] at h
    omega
  have hDegree (x : Fin 18) : G.degree x = 5 + if x ∈ H then 1 else 0 := by
    have hLo := hMin x
    have hHi := hMax x
    by_cases hx : x ∈ H
    · have := (hH x).mp hx
      simp [hx]
      omega
    · have := (hH x).not.mp hx
      simp [hx]
      omega
  have hHcard : H.card = 6 := by
    have h := G.sum_degrees_eq_twice_card_edges
    simp_rw [hDegree] at h
    rw [hCount, hEdges] at h
    omega
  have hLcard : L.card = 12 := by
    have h := card_sdiff_add_card_eq_card (subset_univ H)
    change L.card + H.card = (univ : Finset (Fin 18)).card at h
    rw [hHcard, card_univ, Fintype.card_fin] at h
    omega
  have hSplit (x : Fin 18) : (H.filter (G.Adj x)).card + (L.filter (G.Adj x)).card = G.degree x := by
    rw [← card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _)), ← filter_union, hJoin]
    have hSet : univ.filter (G.Adj x) = G.neighborFinset x := by ext y; simp
    rw [hSet, G.card_neighborFinset_eq_degree]
  have hOne (x : Fin 18) (hx : x ∈ L) : (H.filter (G.Adj x)).card ≤ 1 := by
    have hN : (G.neighborFinset x).filter (fun y => y ∈ H) = H.filter (G.Adj x) := by
      ext y
      simp [and_comm]
    have hSum := hLocal x hx
    simp_rw [hDegree] at hSum
    rw [sum_add_distrib, sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree, (hL x).mp hx,
      ← sum_filter, hN] at hSum
    simp only [sum_const, smul_eq_mul, mul_one] at hSum
    omega
  let B := G.induce (H : Set (Fin 18))
  have hFree : B.CliqueFree 4 := (cliqueFree_induce_iff G _ _).mpr (fun C _ hC => hG C hC)
  have hHtype : Fintype.card (H : Set (Fin 18)) = 6 := (Fintype.card_coe H).trans hHcard
  have hTuranBound := CliqueFree.card_edgeFinset_le (r := 3) hFree
  rw [hHtype] at hTuranBound
  have hHupper : B.edgeFinset.card ≤ 12 := hTuranBound
  have hHSum : (∑ x ∈ H, G.degree x) = 36 := by
    have h := sum_congr (rfl : H = H) (fun x hx => show G.degree x = 6 by simp [hDegree, hx])
    rwa [sum_const, smul_eq_mul, hHcard] at h
  have hBalance := sum_congr (rfl : H = H) (fun x _ => hSplit x)
  rw [sum_add_distrib, residue_internal_degree_sum, hHSum,
    sum_induced_cross_contacts_comm (I := L) (R := H)] at hBalance
  change 2 * B.edgeFinset.card + (∑ x ∈ L, (H.filter (G.Adj x)).card) = 36 at hBalance
  have hLmax := sum_le_sum hOne
  rw [sum_const, smul_eq_mul, hLcard, mul_one] at hLmax
  have hHE : B.edgeFinset.card = 12 := by omega
  have hOneExact (x : Fin 18) (hx : x ∈ L) : (H.filter (G.Adj x)).card = 1 := by
    have hRest := sum_le_sum (s := L.erase x) (fun y hy => hOne y (mem_of_mem_erase hy))
    rw [sum_const, smul_eq_mul, card_erase_of_mem hx, hLcard, mul_one] at hRest
    have hSum := sum_erase_add (s := L) (fun y => (H.filter (G.Adj y)).card) hx
    have := hOne x hx
    omega
  have hTuran : B.IsTuranMaximal 3 := by
    refine ⟨hFree, ?_⟩
    intro C _ hC
    have h := CliqueFree.card_edgeFinset_le (r := 3) hC
    rw [hHtype] at h
    rw [hHE]
    exact h
  obtain ⟨iso⟩ : Nonempty (B ≃g turanGraph 6 3) := by
    have h := (isTuranMaximal_iff_nonempty_iso_turanGraph (by decide : 0 < 3)).mp hTuran
    rw [hHtype] at h
    exact h
  have hInternal (z : (H : Set (Fin 18))) : (H.filter (G.Adj z.val)).card = 4 := by
    rw [← induced_degree_eq_card_filter G H z]
    change B.degree z = 4
    let e : B.neighborSet z ≃ (turanGraph 6 3).neighborSet (iso z) :=
      Equiv.subtypeEquiv iso.toEquiv (fun _ => iso.map_rel_iff.symm)
    rw [← B.card_neighborSet_eq_degree, Fintype.card_congr e,
      (turanGraph 6 3).card_neighborSet_eq_degree, edge48_turan_degree]
  have hOutside (z : (H : Set (Fin 18))) : (L.filter (G.Adj z.val)).card = 2 := by
    have h := hSplit z.val
    have hDz : G.degree z.val = 6 := by simp [hDegree]
    rw [hInternal z, hDz] at h
    omega
  let x := iso.symm (0 : Fin 6)
  let y := iso.symm (3 : Fin 6)
  have hxy : x.val ≠ y.val := by
    intro h
    have hh := iso.symm.injective (show x = y from Subtype.ext h)
    exact (by decide : (0 : Fin 6) ≠ 3) hh
  have hNonadj : ¬G.Adj x.val y.val := by
    intro h
    have hh : (turanGraph 6 3).Adj 0 3 := iso.symm.map_rel_iff.mp h
    exact (by decide : ¬(turanGraph 6 3).Adj 0 3) hh
  let P : Finset (Fin 18) := {x.val, y.val}
  have hP : P.card = 2 := by simp [P, hxy]
  have hPH : P ⊆ H := by simp [P, insert_subset_iff]
  have hPInd : G.IsIndepSet P := by
    intro a ha b hb hab
    simp only [mem_coe, P, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hNonadj
    · exact fun h => hNonadj h.symm
    · exact (hab rfl).elim
  let A := (L.filter (G.Adj x.val)) ∪ (L.filter (G.Adj y.val))
  have hAL : A ⊆ L := union_subset (filter_subset _ _) (filter_subset _ _)
  have hDisA : Disjoint (L.filter (G.Adj x.val)) (L.filter (G.Adj y.val)) := by
    apply Finset.disjoint_left.mpr
    intro z hxz hyz
    obtain ⟨hz, hxz⟩ := mem_filter.mp hxz
    have hSub : P ⊆ H.filter (G.Adj z) := by
      simp [P, insert_subset_iff, hxz.symm, (mem_filter.mp hyz).2.symm]
    have h := card_le_card hSub
    rw [hP, hOneExact z hz] at h
    omega
  have hA : A.card = 4 := by
    change ((L.filter (G.Adj x.val)) ∪ (L.filter (G.Adj y.val))).card = 4
    rw [card_union_of_disjoint hDisA, hOutside x, hOutside y]
  let S := L \ A
  have hS : S.card = 8 := by
    have h := card_sdiff_add_card_eq_card hAL
    change S.card + A.card = L.card at h
    omega
  have hSL : S ⊆ L := sdiff_subset
  have hAnti (u : Fin 18) (hu : u ∈ S) (a : Fin 18) (ha : a ∈ P) : ¬G.Adj u a := by
    have huL := hSL hu
    have huA := (mem_sdiff.mp hu).2
    simp only [P, mem_insert, mem_singleton] at ha
    intro h
    rcases ha with rfl | rfl
    · exact huA (mem_union_left _ (mem_filter.mpr ⟨huL, h.symm⟩))
    · exact huA (mem_union_right _ (mem_filter.mpr ⟨huL, h.symm⟩))
  have hAlpha (T : Finset (Fin 18)) (hTS : T ⊆ S) (hT : G.IsIndepSet T) : T.card ≤ 2 := by
    have hDisPT := hDis.mono hPH (hTS.trans hSL)
    have hUnion : G.IsIndepSet (P ∪ T : Finset (Fin 18)) := by
      intro u hu a ha hne hadj
      rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp ha with ha | ha
      · exact hPInd hu ha hne hadj
      · exact hAnti a (hTS ha) u hu hadj.symm
      · exact hAnti u (hTS hu) a ha hadj
      · exact hT hu ha hne hadj
    have h := four_five_independent_card_le_four hGc hUnion
    rw [card_union_of_disjoint hDisPT, hP] at h
    omega
  have hLower := four_three_eight_induced_edges_ge_sixteen hG hS hAlpha
  have hLwithin (z : Fin 18) (hz : z ∈ L) : (L.filter (G.Adj z)).card = 4 := by
    have h := hSplit z
    rw [hOneExact z hz, (hL z).mp hz] at h
    omega
  have hRow (z : Fin 18) : (L.filter (G.Adj z)).card =
      (A.filter (G.Adj z)).card + (S.filter (G.Adj z)).card := by
    have hJoinAS : A ∪ S = L := union_sdiff_of_subset hAL
    have hDisAS : Disjoint A S := disjoint_left.mpr fun _ ha hs => (mem_sdiff.mp hs).2 ha
    rw [← hJoinAS, filter_union, card_union_of_disjoint (hDisAS.mono (filter_subset _ _) (filter_subset _ _))]
  have hAledger : 2 * (G.induce (A : Set (Fin 18))).edgeFinset.card +
      (∑ z ∈ A, (S.filter (G.Adj z)).card) = 16 := by
    have h := sum_congr (rfl : A = A) (fun z hz => (hRow z).symm.trans (hLwithin z (hAL hz)))
    rwa [sum_add_distrib, residue_internal_degree_sum, sum_const, smul_eq_mul, hA] at h
  have hSledger : (∑ z ∈ S, (A.filter (G.Adj z)).card) +
      2 * (G.induce (S : Set (Fin 18))).edgeFinset.card = 32 := by
    have h := sum_congr (rfl : S = S) (fun z hz => (hRow z).symm.trans (hLwithin z (hSL hz)))
    rwa [sum_add_distrib, residue_internal_degree_sum, sum_const, smul_eq_mul, hS] at h
  rw [sum_induced_cross_contacts_comm S A] at hAledger
  have hFreeA : (G.induce (A : Set (Fin 18))).CliqueFree 4 :=
    (cliqueFree_induce_iff G _ _).mpr (fun C _ hC => hG C hC)
  have hAupper := CliqueFree.card_edgeFinset_le (r := 3) hFreeA
  dsimp only at hAupper
  have hAtype : Fintype.card (A : Set (Fin 18)) = 4 := (Fintype.card_coe A).trans hA
  rw [hAtype] at hAupper
  change (G.induce (A : Set (Fin 18))).edgeFinset.card ≤ 5 at hAupper
  omega

open Classical in
/-- Every eighteen-vertex `(4,5)` graph of size 48 has a degree-five
five-cycle root with a tight twelve-vertex exterior and total crossing width twelve. -/
theorem four_five_eighteen_edge48_cycle_root {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card = 48) :
    ∃ v : Fin 18, G.degree v = 5 ∧
      let N := G.neighborFinset v
      let S := Gᶜ.neighborFinset v
      S.card = 12 ∧ (G.induce (S : Set (Fin 18))).edgeFinset.card = 26 ∧
      ∃ eN : Fin 5 ↪ Fin 18, univ.map eN = N ∧
        (∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows eighteenEdge48CycleRows).Adj i j) ∧
        (∀ i, 2 ≤ (S.filter (G.Adj (eN i))).card) ∧
        (∑ i : Fin 5, (S.filter (G.Adj (eN i))).card) = 12 := by
  obtain ⟨v, hv, hExcess⟩ := four_five_eighteen_edge48_excess_root_exists hG hGc hEdges
  exact ⟨v, hv, four_five_eighteen_edge48_excess_root_cycle hG hGc hEdges v hv hExcess⟩

end Erdos151.Order67
