import Order67FourFiveEighteenLink
import Order67FourFiveClosedDegree

/-! The degree-five links in a putative 47-edge graph force a four-clique. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem residual_eighteen_edges_ge_48 {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 48 ≤ G.edgeFinset.card := by
  by_contra! hEdges
  have hMin := four_five_eighteen_sparse_degree_ge_five hG hGc (by omega)
  let H := (univ : Finset (Fin 18)).filter (fun x => 6 ≤ G.degree x)
  let L := (univ : Finset (Fin 18)) \ H
  have hH (x : Fin 18) : x ∈ H ↔ 6 ≤ G.degree x := by simp [H]
  have hL (x : Fin 18) : x ∈ L ↔ G.degree x = 5 := by
    have h := hMin x
    simp only [L, mem_sdiff, mem_univ, true_and, hH]
    omega
  have hDis : Disjoint H L := disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hy).2 hx
  have hJoin : H ∪ L = univ := union_sdiff_of_subset (subset_univ H)
  have hDegreeTotal := G.sum_degrees_eq_twice_card_edges
  have hCountIneq := sum_le_sum (s := (univ : Finset (Fin 18))) (f := fun x => 5 + if x ∈ H then 1 else 0)
    (g := fun x => G.degree x) (fun x _ => by
      by_cases hx : x ∈ H
      · simpa [hx] using (hH x).mp hx
      · simpa [hx] using hMin x)
  rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin, ← sum_filter] at hCountIneq
  have hHsmall : H.card ≤ 4 := by
    have h : (∑ x ∈ univ.filter (fun y : Fin 18 => y ∈ H), (1 : Nat)) = H.card := by simp
    rw [h, hDegreeTotal] at hCountIneq
    omega
  have hOneNear (v : Fin 18) (hv : G.degree v = 5) (x : Fin 18) (hx : G.Adj v x) :
      G.degree x + 41 ≤ G.edgeFinset.card := by
    let N := G.neighborFinset v
    have hxN : x ∈ N := (G.mem_neighborFinset _ _).mpr hx
    have hCard : N.card = 5 := (G.card_neighborFinset_eq_degree v).trans hv
    have hOther := sum_le_sum (s := N.erase x) (fun y _ => hMin y)
    rw [sum_const, smul_eq_mul, card_erase_of_mem hxN, hCard] at hOther
    have hSplit := sum_erase_add (s := N) (fun y => G.degree y) hxN
    have hSum := (four_five_eighteen_small_link_properties hG hGc (by omega) v hv).1
    change (∑ y ∈ N, G.degree y) + 21 ≤ G.edgeFinset.card at hSum
    omega
  have hMax (x : Fin 18) : G.degree x ≤ 6 := by
    by_contra! hx
    have hSub : G.neighborFinset x ⊆ H := by
      intro y hy
      by_contra hyH
      have hyL : y ∈ L := mem_sdiff.mpr ⟨mem_univ _, hyH⟩
      have h := hOneNear y ((hL y).mp hyL) x ((G.mem_neighborFinset _ _).mp hy).symm
      omega
    have h := card_le_card hSub
    rw [G.card_neighborFinset_eq_degree] at h
    omega
  have hDegree (x : Fin 18) : G.degree x = 5 + if x ∈ H then 1 else 0 := by
    have hLo := hMin x
    have hHi := hMax x
    by_cases hx : x ∈ H
    · have h := (hH x).mp hx
      simp [hx]
      omega
    · have h := (hH x).not.mp hx
      simp [hx]
      omega
  have hExact : G.edgeFinset.card = 47 := by
    by_contra! hNe
    have hCap : G.edgeFinset.card ≤ 46 := by omega
    obtain ⟨v, _, hv⟩ := exists_min_image (univ : Finset (Fin 18)) (fun y => G.degree y) univ_nonempty
    have hSum := sum_le_sum (s := (univ : Finset (Fin 18))) hv
    rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, hDegreeTotal] at hSum
    have hV : G.degree v = 5 := by have h := hMin v; omega
    have hClose (x : Fin 18) (hx : G.degree x = 5) (y : Fin 18) (hy : G.Adj x y) : G.degree y = 5 := by
      have h := hOneNear x hx y hy
      have hLo := hMin y
      omega
    have hReg := four_five_closed_min_degree_is_regular hG hGc (by decide) (by decide) hMin hV hClose
    have hRegSum := hDegreeTotal
    simp only [hReg, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hRegSum
    have h := four_five_eighteen_small_link_properties hG hGc (by omega) v hV |>.1
    simp only [hReg, sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree] at h
    omega
  have hHcard : H.card = 4 := by
    have h := hDegreeTotal
    simp_rw [hDegree] at h
    rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin, ← sum_filter] at h
    have hf : (∑ x ∈ univ.filter (fun y : Fin 18 => y ∈ H), (1 : Nat)) = H.card := by simp
    rw [hf] at h
    omega
  have hLcard : L.card = 14 := by
    have h := card_sdiff_add_card_eq_card (subset_univ H)
    change L.card + H.card = (univ : Finset (Fin 18)).card at h
    rw [hHcard, card_univ, Fintype.card_fin] at h
    omega
  have hNH (x : Fin 18) : (G.neighborFinset x).filter (fun y => y ∈ H) = H.filter (G.Adj x) := by
    ext y
    simp [and_comm]
  have hNsplit (x : Fin 18) :
      (H.filter (G.Adj x)).card + (L.filter (G.Adj x)).card = G.degree x := by
    rw [← card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _)), ← filter_union, hJoin]
    have hSet : univ.filter (G.Adj x) = G.neighborFinset x := by ext y; simp
    rw [hSet, G.card_neighborFinset_eq_degree]
  have hOne (x : Fin 18) (hx : x ∈ L) : (H.filter (G.Adj x)).card ≤ 1 := by
    have hxDegree := (hL x).mp hx
    have hLocal := (four_five_eighteen_small_link_properties hG hGc (by omega) x hxDegree).1
    simp_rw [hDegree] at hLocal
    rw [sum_add_distrib, sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree, hxDegree, ← sum_filter, hNH] at hLocal
    simp only [sum_const, smul_eq_mul, mul_one] at hLocal
    omega
  have hHEcap : (G.induce (H : Set (Fin 18))).edgeFinset.card ≤ 5 := by
    have hFree : (G.induce (H : Set (Fin 18))).CliqueFree 4 := (cliqueFree_induce_iff G _ _).mpr
      (fun Q _ hQ => hG Q hQ)
    have hCap := CliqueFree.card_edgeFinset_le (r := 3) hFree
    have hc : Fintype.card (H : Set (Fin 18)) = 4 := (Fintype.card_coe H).trans hHcard
    rw [hc] at hCap
    exact hCap
  have hHSum : (∑ x ∈ H, G.degree x) = 24 := by
    have h := sum_congr (rfl : H = H) (fun x hx => show G.degree x = 6 by simp [hDegree, hx])
    rwa [sum_const, smul_eq_mul, hHcard] at h
  have hCount := sum_congr (rfl : H = H) (fun x _ => hNsplit x)
  rw [sum_add_distrib, residue_internal_degree_sum, hHSum, sum_induced_cross_contacts_comm (I := L) (R := H)] at hCount
  have hLupper := sum_le_sum hOne
  rw [sum_const, smul_eq_mul, hLcard, mul_one] at hLupper
  have hHE : (G.induce (H : Set (Fin 18))).edgeFinset.card = 5 := by omega
  have hOneExact (x : Fin 18) (hx : x ∈ L) : (H.filter (G.Adj x)).card = 1 := by
    have hRest := sum_le_sum (s := L.erase x) (fun y hy => hOne y (mem_of_mem_erase hy))
    rw [sum_const, smul_eq_mul, card_erase_of_mem hx, hLcard, mul_one] at hRest
    have hSplit := sum_erase_add (s := L) (fun y => (H.filter (G.Adj y)).card) hx
    have h := hOne x hx
    omega
  obtain ⟨h, hh, hThree⟩ : ∃ h ∈ H, 3 ≤ (H.filter (G.Adj h)).card := by
    by_contra! hSmall
    have h := sum_le_sum (s := H) (fun x hx => show (H.filter (G.Adj x)).card ≤ 2 by
      have hLt := hSmall x hx
      omega)
    rw [residue_internal_degree_sum, hHE, sum_const, smul_eq_mul, hHcard] at h
    omega
  have hMaxThree : (H.filter (G.Adj h)).card ≤ 3 := by
    have hSub : H.filter (G.Adj h) ⊆ H.erase h := by
      intro x hx
      obtain ⟨hxH, hAdj⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨hAdj.ne.symm, hxH⟩
    have h := card_le_card hSub
    rw [card_erase_of_mem hh, hHcard] at h
    exact h
  let Q := L.filter (G.Adj h)
  have hQcard : Q.card = 3 := by
    have hSplit := hNsplit h
    have hd : G.degree h = 6 := by simp [hDegree, hh]
    change (H.filter (G.Adj h)).card + Q.card = G.degree h at hSplit
    omega
  have hWithin (x : Fin 18) (hx : x ∈ Q) : (Q.filter (G.Adj x)).card = 2 := by
    obtain ⟨hxL, hhx⟩ := mem_filter.mp hx
    have hxDegree := (hL x).mp hxL
    have hhN : h ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).mpr hhx.symm
    have hhDegree : G.degree h = 6 := by simp [hDegree, hh]
    have hLink := (four_five_eighteen_small_link_properties hG hGc (by omega) x hxDegree).2
      ⟨h, hhN, by omega⟩ h hhN
    have hSingle : H.filter (G.Adj x) = {h} := by
      symm
      apply eq_of_subset_of_card_le
        (show {h} ⊆ H.filter (G.Adj x) from singleton_subset_iff.mpr (mem_filter.mpr ⟨hh, hhx.symm⟩))
      simp [hOneExact x hxL]
    have hSame : Q.filter (G.Adj x) = (G.neighborFinset x).filter (G.Adj h) := by
      ext y
      constructor
      · intro hy
        obtain ⟨hyQ, hxy⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxy, (mem_filter.mp hyQ).2⟩
      · intro hy
        obtain ⟨hyN, hhy⟩ := mem_filter.mp hy
        have hxy := (G.mem_neighborFinset _ _).mp hyN
        have hyL : y ∈ L := mem_sdiff.mpr ⟨mem_univ _, fun hyH => by
          have hy : y ∈ H.filter (G.Adj x) := mem_filter.mpr ⟨hyH, hxy⟩
          rw [hSingle] at hy
          exact hhy.ne (mem_singleton.mp hy).symm⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hyL, hhy⟩, hxy⟩
    rwa [hSame]
  have hClique : G.IsClique (Q : Set (Fin 18)) := by
    intro x hx y hy hne
    have hSub : Q.filter (G.Adj x) ⊆ Q.erase x := fun z hz =>
      mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm, (mem_filter.mp hz).1⟩
    have hEq : Q.filter (G.Adj x) = Q.erase x := eq_of_subset_of_card_le hSub (by
      rw [hWithin x hx, card_erase_of_mem hx, hQcard])
    exact (mem_filter.mp (show y ∈ Q.filter (G.Adj x) by
      rw [hEq]; exact mem_erase.mpr ⟨hne.symm, hy⟩)).2
  exact hG (insert h Q) ((show G.IsNClique 3 Q from ⟨hClique, hQcard⟩).insert
    (fun x hx => (mem_filter.mp hx).2))

end Erdos151.Order67
