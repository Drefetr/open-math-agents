import Order67NineAnchorDensitySixteen
import Order67NineAnchorPhysicalBudget
import Order67TenAnchorOrderTen

/-! At order sixteen and size 32, a size-three private group needs at least nine cross edges. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

private theorem indep_map_comap {α β : Type*} {G : SimpleGraph β} {f : α ↪ β} {U : Finset α}
    (hU : (G.comap f).IsIndepSet U) : G.IsIndepSet (U.map f) := by
  intro x hx y hy hne hxy
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
  exact hU hi hj (fun he => hne (congrArg f he)) hxy

open Classical in
theorem nine_anchor_actual_sixteen_density {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (hOrder : (residue (G := G) I).card = 16) :
    let R := residue (G := G) I
    let edges := (G.induce (R : Set (Fin 67))).edgeFinset.card
    32 ≤ edges ∧ (edges = 32 → ∀ x ∈ R, (R.filter (G.Adj x)).card = 4) := by
  let R := residue (G := G) I
  let A := G.induce (R : Set (Fin 67))
  let e : Fin 16 ≃ R := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hOrder)).symm
  let f : Fin 16 ↪ Fin 67 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let B := A.comap e
  let iso : B ≃g A := Iso.comap e A
  have hCl : B.CliqueFree 4 := hG.comap (SimpleGraph.Embedding.comap f G).isContained
  have hCo : Bᶜ.CliqueFree 5 := by
    intro U hU
    have hInd : B.IsIndepSet U := by simpa only [isClique_compl] using hU.1
    have hSub : U.map f ⊆ R := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact (e i).property
    have hCap := nine_anchor_residue_independence_le_four hNo14 hI hSize hSub (indep_map_comap hInd)
    rw [card_map, hU.2] at hCap
    omega
  change 32 ≤ A.edgeFinset.card ∧ (A.edgeFinset.card = 32 → ∀ x ∈ R, (R.filter (G.Adj x)).card = 4)
  refine ⟨(residual_sixteen_edges_ge_32 hCl hCo).trans_eq iso.card_edgeFinset_eq, ?_⟩
  intro hEdges x hx
  have hReg := residual_sixteen_regular_of_edges_eq_32 hCl hCo (iso.card_edgeFinset_eq.trans hEdges)
  have hd := iso.degree_eq (e.symm ⟨x, hx⟩)
  change A.degree (e (e.symm ⟨x, hx⟩)) = B.degree (e.symm ⟨x, hx⟩) at hd
  rw [Equiv.apply_symm_apply, hReg.degree_eq] at hd
  exact (induced_degree_eq_card_filter G R ⟨x, hx⟩).symm.trans hd

private theorem independent_pair {G : SimpleGraph (Fin 67)} {x y : Fin 67} (hMiss : ¬ G.Adj x y) :
    G.IsIndepSet ({x, y} : Finset (Fin 67)) := by
  intro u hu v hv hne huv
  simp only [mem_coe, mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact hne rfl
  · exact hMiss huv
  · exact hMiss huv.symm
  · exact hne rfl

open Classical in
private theorem independent_pair_in_large_set {G : SimpleGraph (Fin 67)} {T : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hCard : 4 ≤ T.card) :
    ∃ J ⊆ T, J.card = 2 ∧ G.IsIndepSet J := by
  by_contra hNo
  have hCl : G.IsClique (T : Set (Fin 67)) := by
    intro x hx y hy hne
    by_contra hMiss
    exact hNo ⟨{x, y}, insert_subset hx (singleton_subset_iff.mpr hy), by simp [hne], independent_pair hMiss⟩
  obtain ⟨U, hSub, hFour⟩ := exists_subset_card_eq hCard
  exact hG U ⟨hCl.subset hSub, hFour⟩

open Classical in
theorem nine_anchor_sixteen_size_three_cross_ge_nine {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (ha : a ∈ I)
    (hOrder : (residue (G := G) I).card = 16)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 32)
    (hThree : (privateGroup (G := G) I a).card = 3) :
    9 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let S := R \ T
  let neighbors (x : Fin 67) := P.filter (G.Adj x)
  have hReg : ∀ x ∈ R, (R.filter (G.Adj x)).card = 4 :=
    (nine_anchor_actual_sixteen_density hG hNo14 hI hSize hOrder).2 hEdges
  change R.card = 16 at hOrder
  change P.card = 3 at hThree
  by_contra! hCross
  change crossContacts (G := G) I R a < 9 at hCross
  have hAlpha (U : Finset (Fin 67)) (hU : U ⊆ T) (hInd : G.IsIndepSet U) : U.card ≤ 2 := by
    have h := local_anchor_untouched_independent_budget hNo14 hI ha (P := P) Subset.rfl hU hInd
    rw [hThree, hSize] at h
    omega
  have hUpper := card_le_eight_of_independent_two hG hAlpha
  have hSpent := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hSpent
  have hEight : T.card = 8 := by omega
  have hCrossExact : crossContacts (G := G) I R a = 8 := by omega
  have hSub : T ⊆ R := fun _ hx => (mem_tenAnchorUntouched.mp hx).1
  have hS : S.card = 8 := by
    have h := card_sdiff_add_card_eq_card hSub
    change S.card + T.card = R.card at h
    omega
  let K := G.induce (T : Set (Fin 67))
  let f : T ↪ Fin 67 := Function.Embedding.subtype _
  have hKCl : K.CliqueFree 4 := hG.comap (SimpleGraph.Embedding.comap f G).isContained
  have hKInd (U : Finset T) (hInd : K.IsIndepSet U) : U.card ≤ 2 := by
    have hUS : U.map f ⊆ T := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact i.property
    simpa only [card_map] using hAlpha (U.map f) hUS (indep_map_comap hInd)
  have hTdeg (x : Fin 67) (hx : x ∈ T) : 4 ≤ (T.filter (G.Adj x)).card := by
    rw [← induced_degree_eq_card_filter G T ⟨x, hx⟩]
    have hTK : Fintype.card (T : Set (Fin 67)) = 8 := by
      change Fintype.card T = 8
      simpa only [Fintype.card_coe] using hEight
    exact eight_degree_of_independent_two K hTK hKCl hKInd ⟨x, hx⟩
  have hMiss (x : Fin 67) (hx : x ∈ S) (y : Fin 67) (hy : y ∈ T) : ¬ G.Adj x y := by
    intro hxy
    have hFilters : T.filter (G.Adj y) ⊆ R.filter (G.Adj y) := fun z hz =>
      mem_filter.mpr ⟨hSub (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
    have hLe : (R.filter (G.Adj y)).card ≤ (T.filter (G.Adj y)).card := by
      rw [hReg y (hSub hy)]
      exact hTdeg y hy
    have hEq := eq_of_subset_of_card_le hFilters hLe
    have hxFilt : x ∈ R.filter (G.Adj y) := mem_filter.mpr ⟨(mem_sdiff.mp hx).1, hxy.symm⟩
    exact (mem_sdiff.mp hx).2 (mem_filter.mp (hEq.symm ▸ hxFilt)).1
  have hZero : (∑ x ∈ T, (neighbors x).card) = 0 := by
    apply sum_eq_zero
    intro x hx
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun p hp =>
      (mem_tenAnchorUntouched.mp hx).2 p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have hSum : (∑ x ∈ S, (neighbors x).card) = 8 := by
    have h := sum_sdiff (f := fun x => (neighbors x).card) hSub
    change (∑ x ∈ S, (neighbors x).card) + (∑ x ∈ T, (neighbors x).card) = crossContacts (G := G) I R a at h
    simpa only [hZero, Nat.add_zero, hCrossExact] using h
  have hPos (x : Fin 67) (hx : x ∈ S) : 1 ≤ (neighbors x).card := by
    by_contra! hNone
    have he : neighbors x = ∅ := card_eq_zero.mp (by omega)
    apply (mem_sdiff.mp hx).2
    refine mem_tenAnchorUntouched.mpr ⟨(mem_sdiff.mp hx).1, fun p hp hpAdj => ?_⟩
    have hmem : p ∈ neighbors x := mem_filter.mpr ⟨hp, hpAdj⟩
    simp only [he, notMem_empty] at hmem
  have hOne (x : Fin 67) (hx : x ∈ S) : (neighbors x).card = 1 := by
    have hEq : (∑ _ ∈ S, (1 : Nat)) = ∑ y ∈ S, (neighbors y).card := by
      simp [hS, hSum]
    exact ((sum_eq_sum_iff_of_le hPos).mp hEq x hx).symm
  obtain ⟨U, hUT, hUCard, hUInd⟩ := independent_pair_in_large_set hG (T := T) (by omega)
  let fiber (p : Fin 67) := S.filter fun x => neighbors x = {p}
  have hFiber (p : Fin 67) (hp : p ∈ P) : (fiber p).card ≤ 2 := by
    have hCl : G.IsClique (fiber p : Set (Fin 67)) := by
      intro x hx y hy hne
      by_contra hxy
      let W : Finset (Fin 67) := {x, y}
      have hWS : W ⊆ S := insert_subset (mem_filter.mp hx).1 (singleton_subset_iff.mpr (mem_filter.mp hy).1)
      have hWInd : G.IsIndepSet W := independent_pair hxy
      have hWT (z : Fin 67) (hz : z ∈ W) : z ∈ tenAnchorUntouched G I (P.erase p) := by
        have hzFiber : z ∈ fiber p := by
          simp only [W, mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        obtain ⟨hzS, hzEq⟩ := mem_filter.mp hzFiber
        refine mem_tenAnchorUntouched.mpr ⟨(mem_sdiff.mp hzS).1, fun q hq hAdj => ?_⟩
        have hmem : q ∈ neighbors z := mem_filter.mpr ⟨mem_of_mem_erase hq, hAdj⟩
        exact (mem_erase.mp hq).1 (by simpa only [hzEq, mem_singleton] using hmem)
      have hU' : U ⊆ tenAnchorUntouched G I (P.erase p) := by
        intro z hz
        obtain ⟨hzR, hzMiss⟩ := mem_tenAnchorUntouched.mp (hUT hz)
        exact mem_tenAnchorUntouched.mpr ⟨hzR, fun q hq => hzMiss q (mem_of_mem_erase hq)⟩
      have hInd : G.IsIndepSet (U ∪ W : Finset (Fin 67)) := by
        intro u hu v hv huv hAdj
        rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
        · exact hUInd hu hv huv hAdj
        · exact hMiss v (hWS hv) u (hUT hu) hAdj.symm
        · exact hMiss u (hWS hu) v (hUT hv) hAdj
        · exact hWInd hu hv huv hAdj
      have hDis : Disjoint U W := Finset.disjoint_left.mpr fun z hz hzw =>
        (mem_sdiff.mp (hWS hzw)).2 (hUT hz)
      have hBudget := local_anchor_untouched_independent_budget hNo14 hI ha (P := P.erase p)
        (erase_subset _ _) (union_subset hU' hWT) hInd
      rw [card_union_of_disjoint hDis, hUCard, show W.card = 2 by simp [W, hne],
        card_erase_of_mem hp, hThree, hSize] at hBudget
      omega
    by_contra! hBig
    obtain ⟨M, hM, hCard⟩ := exists_subset_card_eq (show 3 ≤ (fiber p).card by omega)
    have hTri : G.IsNClique 3 M := ⟨hCl.subset hM, hCard⟩
    apply hG _ (hTri.insert (a := p) ?_)
    intro x hx
    have hmem : p ∈ neighbors x := by rw [(mem_filter.mp (hM hx)).2]; simp
    exact (mem_filter.mp hmem).2.symm
  have hCover : S ⊆ P.biUnion fiber := by
    intro x hx
    obtain ⟨p, hp⟩ := card_eq_one.mp (hOne x hx)
    have hm : p ∈ neighbors x := by rw [hp]; simp
    exact mem_biUnion.mpr ⟨p, (mem_filter.mp hm).1, mem_filter.mpr ⟨hx, hp⟩⟩
  have hBound := (card_le_card hCover).trans card_biUnion_le
  have hTotal := sum_le_sum (s := P) hFiber
  rw [sum_const, smul_eq_mul, hThree] at hTotal
  omega

end Erdos151.Order67
